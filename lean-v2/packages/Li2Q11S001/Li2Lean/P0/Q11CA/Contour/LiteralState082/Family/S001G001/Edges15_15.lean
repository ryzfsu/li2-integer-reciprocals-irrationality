/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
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
def q11EdgeS001G001082E2U : Rat := ((80844008226131774009 : Rat) / 200202768009426205000)
def q11EdgeS001G001082E2LogArgument : Rat := ((6748420809713254273311155360457447932081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082E2AtanArgument : Rat := ((80844008226131774009 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082E2U_exact : q11EdgeS001G001082X - 2 = q11EdgeS001G001082E2U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 1 - (2 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (80844008226131774009 : Int) * 200202768009426205000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082X - (2 : Rat)) = N3.frac (80844008226131774009) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082E2U = N3.frac (80844008226131774009) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80844008226131774009 : Int) * 200202768009426205000 = (80844008226131774009 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X - (2 : Rat)) = q11EdgeS001G001082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082E2LogArgument_exact : q11EdgeS001G001082E2U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082E2LogArgument := by
  have hBridge1 : q11EdgeS001G001082E2U = N3.frac (80844008226131774009) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80844008226131774009 : Int) * (80844008226131774009 : Int) * (40081148318636128665559733340702025000000 : Int) = (6535753666066861945211155360457447932081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082E2U * q11EdgeS001G001082E2U) = N3.frac (6535753666066861945211155360457447932081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2U ^ 2) = (q11EdgeS001G001082E2U * q11EdgeS001G001082E2U) := pow_two q11EdgeS001G001082E2U
  have hBridge8 : (q11EdgeS001G001082E2U ^ 2) = N3.frac (6535753666066861945211155360457447932081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6535753666066861945211155360457447932081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (6748420809713254273311155360457447932081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082E2U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (6748420809713254273311155360457447932081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082E2LogArgument = N3.frac (6748420809713254273311155360457447932081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6748420809713254273311155360457447932081 : Int) * 40081148318636128665559733340702025000000 = (6748420809713254273311155360457447932081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082E2U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082E2AtanArgument_exact : q11EdgeS001G001082E2U / q11EdgeS001G001082Y = q11EdgeS001G001082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G001082E2U = N3.frac (80844008226131774009) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80844008226131774009 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (80844008226131774009 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082E2U / q11EdgeS001G001082Y) = N3.frac (80844008226131774009) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082E2AtanArgument = N3.frac (80844008226131774009) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80844008226131774009 : Int) * 14583111590000000000 = (80844008226131774009 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082E2U / q11EdgeS001G001082Y) = q11EdgeS001G001082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082E2LogK : Int := -2
def q11EdgeS001G001082E2LogDown : Rat := ((370247233957 : Rat) / 549755813888)
def q11EdgeS001G001082E2LogUp : Rat := ((740494467915 : Rat) / 1099511627776)
def q11EdgeS001G001082E2LogY : Rat := ((-179508579931 : Rat) / 920003047845)
theorem q11EdgeS001G001082E2LogK_exact : logRed q11EdgeS001G001082E2LogArgument = q11EdgeS001G001082E2LogK := by
  have hBridge1 : q11EdgeS001G001082E2LogArgument = N3.frac (6748420809713254273311155360457447932081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10118865312896516253634217878246364442321 : Int) * 6748420809713254273311155360457447932081 + (-1703702715934564361098787003706107688410 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082E2LogArgument.num = (6748420809713254273311155360457447932081 : Int) ∧ q11EdgeS001G001082E2LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (10118865312896516253634217878246364442321) (-1703702715934564361098787003706107688410) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6748420809713254273311155360457447932081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6748420809713254273311155360457447932081 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6748420809713254273311155360457447932081 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6748420809713254273311155360457447932081 : Int) * 4 * (10020287079659032166389933335175506250000 : Int) = (6748420809713254273311155360457447932081 : Int) * 40081148318636128665559733340702025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G001082E2LogArgument / pow2z (-2 : Int)) = N3.frac (6748420809713254273311155360457447932081) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (10020287079659032166389933335175506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10020287079659032166389933335175506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (6748420809713254273311155360457447932081 : Int) * 3 ≤ (4 : Int) * 10020287079659032166389933335175506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19835885889496365845626267259329681203757 rfl
  have hBridge43 : (q11EdgeS001G001082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10020287079659032166389933335175506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10020287079659032166389933335175506249999 rfl
  have hInt46 : (2 : Int) * 10020287079659032166389933335175506250000 ≤ (6748420809713254273311155360457447932081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204688269821698487153599411021331296243 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS001G001082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6748420809713254273311155360457447932081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS001G001082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS001G001082E2LogDown_exact : rdn (q11EdgeS001G001082E2LogArgument / pow2z q11EdgeS001G001082E2LogK) = q11EdgeS001G001082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G001082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G001082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G001082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G001082E2LogArgument = N3.frac (6748420809713254273311155360457447932081) (40081148318636128665559733340702025000000) := rfl
  have hInt11 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6748420809713254273311155360457447932081 : Int) * 4 * (10020287079659032166389933335175506250000 : Int) = (6748420809713254273311155360457447932081 : Int) * 40081148318636128665559733340702025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082E2LogArgument / pow2z q11EdgeS001G001082E2LogK) = N3.frac (6748420809713254273311155360457447932081) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10020287079659032166389933335175506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (740494467914 : Int) * 10020287079659032166389933335175506250000 ≤ (6748420809713254273311155360457447932081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7608201255412024439078679385813938581856 rfl
  have hInt19 : (6748420809713254273311155360457447932081 : Int) * 1099511627776 < ((740494467914 : Int)+1) * 10020287079659032166389933335175506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412085824247007727311253949361567668143 rfl
  have hBridge20 : (rdn (q11EdgeS001G001082E2LogArgument / pow2z q11EdgeS001G001082E2LogK)) = N3.frac (740494467914) 1099511627776 := root129_rdn_cert (740494467914 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G001082E2LogDown = N3.frac (370247233957) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (740494467914 : Int) * 549755813888 = (370247233957 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G001082E2LogArgument / pow2z q11EdgeS001G001082E2LogK)) = q11EdgeS001G001082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G001082E2LogUp_exact : rup (q11EdgeS001G001082E2LogArgument / pow2z q11EdgeS001G001082E2LogK) = q11EdgeS001G001082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G001082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G001082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G001082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G001082E2LogArgument = N3.frac (6748420809713254273311155360457447932081) (40081148318636128665559733340702025000000) := rfl
  have hInt18 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6748420809713254273311155360457447932081 : Int) * 4 * (10020287079659032166389933335175506250000 : Int) = (6748420809713254273311155360457447932081 : Int) * 40081148318636128665559733340702025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G001082E2LogArgument / pow2z q11EdgeS001G001082E2LogK) = N3.frac (6748420809713254273311155360457447932081) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10020287079659032166389933335175506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((740494467915 : Int)-1) * 10020287079659032166389933335175506250000 < (6748420809713254273311155360457447932081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7608201255412024439078679385813938581855 rfl
  have hInt26 : (6748420809713254273311155360457447932081 : Int) * 1099511627776 ≤ (740494467915 : Int) * 10020287079659032166389933335175506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2412085824247007727311253949361567668144 rfl
  have hBridge27 : (rup (q11EdgeS001G001082E2LogArgument / pow2z q11EdgeS001G001082E2LogK)) = N3.frac (740494467915) 1099511627776 := root129_rup_cert (740494467915 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G001082E2LogUp = N3.frac (740494467915) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (740494467915 : Int) * 1099511627776 = (740494467915 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G001082E2LogArgument / pow2z q11EdgeS001G001082E2LogK)) = q11EdgeS001G001082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G001082E2LogY_exact : logCoordinate q11EdgeS001G001082E2LogDown = q11EdgeS001G001082E2LogY := by
  have hBridge1 : q11EdgeS001G001082E2LogDown = N3.frac (370247233957) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((370247233957 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-179508579931 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082E2LogDown - (1 : Rat)) = N3.frac (-179508579931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((370247233957 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (920003047845 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082E2LogDown + (1 : Rat)) = N3.frac (920003047845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-179508579931 : Int) * 549755813888 * (920003047845 : Int) = (-179508579931 : Int) * 549755813888 * (920003047845 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082E2LogDown - (1 : Rat)) / (q11EdgeS001G001082E2LogDown + (1 : Rat))) = N3.frac (-179508579931) (920003047845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082E2LogDown = ((q11EdgeS001G001082E2LogDown - (1 : Rat)) / (q11EdgeS001G001082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082E2LogDown = N3.frac (-179508579931) (920003047845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt23 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-179508579931 : Int) * 920003047845 = (-179508579931 : Int) * 920003047845 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082E2LogDown = q11EdgeS001G001082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082E2LogH0 : Rat := ((537832758151592810037679569944294302239072784737073120088835118284521695734994316807796620389022998791473677209741879364 : Rat) / 530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875)
def q11EdgeS001G001082E2LogH1 : Rat := ((214004800645729625424799796178021905485428162301564829275238833188998231721340050089998830487249 : Rat) / 627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875)
def q11EdgeS001G001082E2LogH2 : Rat := ((152376818680682437264244423295103385114164030580417109785250934034634784 : Rat) / 741115288361278573554729257191449952000821998743690069650457929282796875)
def q11EdgeS001G001082E2LogH3 : Rat := ((128905391645470955445681125614363037934286702969 : Rat) / 875602998512592320259913006746159892187513911875)
def q11EdgeS001G001082E2LogH4 : Rat := ((118524341492649146842804 : Rat) / 1034495743164998105620475)
def q11EdgeS001G001082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082E2LogP1 : Rat := ((32223330268844215964761 : Rat) / 846405608044089359144025)
def q11EdgeS001G001082E2LogP2 : Rat := ((1038343013615011851524736605967053345993787121 : Rat) / 716402453328484625667201550974130820880693200625)
def q11EdgeS001G001082E2LogP3 : Rat := ((33458869860063533243407608414253143897395165725936376556667071643081 : Rat) / 606367054113773378362960301338459051637036180790291875168556487595015625)
def q11EdgeS001G001082E2LogP4 : Rat := ((1078156213923104687264046880458332563943699549312058654768874525930307755149552331865468641 : Rat) / 513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625)
def q11EdgeS001G001082E2LogP5 : Rat := ((34741783762650858981948396875470983947272322798576331265515237546790961986448113794613756051223189639623206559801 : Rat) / 434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625)
def q11EdgeS001G001082E2LogP6 : Rat := ((1119495972312667920645921782205691711935625409963339610522265431633336145962061133902470352129336929808119770829401880595074785055172561 : Rat) / 367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625)
theorem q11EdgeS001G001082E2LogH6_exact : hsum (q11EdgeS001G001082E2LogY ^ 2) 6 0 = q11EdgeS001G001082E2LogH6 := by
  have hBridge1 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt2 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge6 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge8 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082E2LogH5_exact : hsum (q11EdgeS001G001082E2LogY ^ 2) 5 1 = q11EdgeS001G001082E2LogH5 := by
  have hBridge1 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt2 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge6 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge8 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32223330268844215964761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 846405608044089359144025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH6)) = q11EdgeS001G001082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 5 0 q11EdgeS001G001082E2LogH6 q11EdgeS001G001082E2LogH5 q11EdgeS001G001082E2LogH6_exact hBridge32
theorem q11EdgeS001G001082E2LogH4_exact : hsum (q11EdgeS001G001082E2LogY ^ 2) 4 2 = q11EdgeS001G001082E2LogH4 := by
  have hBridge1 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt2 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge6 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge8 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E2LogH4 = N3.frac (118524341492649146842804) (1034495743164998105620475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9310461688484982950584275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32223330268844215964761 : Int) * (1 : Int) * (9310461688484982950584275 : Int) = (32223330268844215964761 : Int) * 846405608044089359144025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH5) = N3.frac (32223330268844215964761) (9310461688484982950584275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9310461688484982950584275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1034495743164998105620475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9310461688484982950584275 + (32223330268844215964761 : Int) * 9) * (1034495743164998105620475 : Int) = (118524341492649146842804 : Int) * 9 * 9310461688484982950584275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH5)) = N3.frac (118524341492649146842804) (1034495743164998105620475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1034495743164998105620475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1034495743164998105620475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118524341492649146842804 : Int) * 1034495743164998105620475 = (118524341492649146842804 : Int) * 1034495743164998105620475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH5)) = q11EdgeS001G001082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 4 1 q11EdgeS001G001082E2LogH5 q11EdgeS001G001082E2LogH4 q11EdgeS001G001082E2LogH5_exact hBridge32
theorem q11EdgeS001G001082E2LogH3_exact : hsum (q11EdgeS001G001082E2LogY ^ 2) 3 3 = q11EdgeS001G001082E2LogH3 := by
  have hBridge1 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt2 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge6 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge8 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E2LogH3 = N3.frac (128905391645470955445681125614363037934286702969) (875602998512592320259913006746159892187513911875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E2LogH4 = N3.frac (118524341492649146842804) (1034495743164998105620475) := rfl
  have hInt19 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1034495743164998105620475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875602998512592320259913006746159892187513911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32223330268844215964761 : Int) * (118524341492649146842804 : Int) * (875602998512592320259913006746159892187513911875 : Int) = (3819249000814909694264981793483053336070429844 : Int) * 846405608044089359144025 * 1034495743164998105620475 := rfl
  have hBridge23 : ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH4) = N3.frac (3819249000814909694264981793483053336070429844) (875602998512592320259913006746159892187513911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875602998512592320259913006746159892187513911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (875602998512592320259913006746159892187513911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 875602998512592320259913006746159892187513911875 + (3819249000814909694264981793483053336070429844 : Int) * 7) * (875602998512592320259913006746159892187513911875 : Int) = (128905391645470955445681125614363037934286702969 : Int) * 7 * 875602998512592320259913006746159892187513911875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH4)) = N3.frac (128905391645470955445681125614363037934286702969) (875602998512592320259913006746159892187513911875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (875602998512592320259913006746159892187513911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (875602998512592320259913006746159892187513911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128905391645470955445681125614363037934286702969 : Int) * 875602998512592320259913006746159892187513911875 = (128905391645470955445681125614363037934286702969 : Int) * 875602998512592320259913006746159892187513911875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH4)) = q11EdgeS001G001082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 3 2 q11EdgeS001G001082E2LogH4 q11EdgeS001G001082E2LogH3 q11EdgeS001G001082E2LogH4_exact hBridge32
theorem q11EdgeS001G001082E2LogH2_exact : hsum (q11EdgeS001G001082E2LogY ^ 2) 2 4 = q11EdgeS001G001082E2LogH2 := by
  have hBridge1 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt2 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge6 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge8 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E2LogH2 = N3.frac (152376818680682437264244423295103385114164030580417109785250934034634784) (741115288361278573554729257191449952000821998743690069650457929282796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E2LogH3 = N3.frac (128905391645470955445681125614363037934286702969) (875602998512592320259913006746159892187513911875) := rfl
  have hInt19 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (875602998512592320259913006746159892187513911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (741115288361278573554729257191449952000821998743690069650457929282796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32223330268844215964761 : Int) * (128905391645470955445681125614363037934286702969 : Int) * (741115288361278573554729257191449952000821998743690069650457929282796875 : Int) = (4153761008426722553298571856813394713999630831679095855159348178075409 : Int) * 846405608044089359144025 * 875602998512592320259913006746159892187513911875 := rfl
  have hBridge23 : ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH3) = N3.frac (4153761008426722553298571856813394713999630831679095855159348178075409) (741115288361278573554729257191449952000821998743690069650457929282796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (741115288361278573554729257191449952000821998743690069650457929282796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (741115288361278573554729257191449952000821998743690069650457929282796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 741115288361278573554729257191449952000821998743690069650457929282796875 + (4153761008426722553298571856813394713999630831679095855159348178075409 : Int) * 5) * (741115288361278573554729257191449952000821998743690069650457929282796875 : Int) = (152376818680682437264244423295103385114164030580417109785250934034634784 : Int) * 5 * 741115288361278573554729257191449952000821998743690069650457929282796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH3)) = N3.frac (152376818680682437264244423295103385114164030580417109785250934034634784) (741115288361278573554729257191449952000821998743690069650457929282796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (741115288361278573554729257191449952000821998743690069650457929282796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741115288361278573554729257191449952000821998743690069650457929282796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152376818680682437264244423295103385114164030580417109785250934034634784 : Int) * 741115288361278573554729257191449952000821998743690069650457929282796875 = (152376818680682437264244423295103385114164030580417109785250934034634784 : Int) * 741115288361278573554729257191449952000821998743690069650457929282796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH3)) = q11EdgeS001G001082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 2 3 q11EdgeS001G001082E2LogH3 q11EdgeS001G001082E2LogH2 q11EdgeS001G001082E2LogH3_exact hBridge32
theorem q11EdgeS001G001082E2LogH1_exact : hsum (q11EdgeS001G001082E2LogY ^ 2) 1 5 = q11EdgeS001G001082E2LogH1 := by
  have hBridge1 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt2 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge6 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge8 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E2LogH1 = N3.frac (214004800645729625424799796178021905485428162301564829275238833188998231721340050089998830487249) (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E2LogH2 = N3.frac (152376818680682437264244423295103385114164030580417109785250934034634784) (741115288361278573554729257191449952000821998743690069650457929282796875) := rfl
  have hInt19 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (741115288361278573554729257191449952000821998743690069650457929282796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32223330268844215964761 : Int) * (152376818680682437264244423295103385114164030580417109785250934034634784 : Int) * (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 : Int) = (4910088553663421150582662730284212169040292208990223175010606539784665266397367686362848846624 : Int) * 846405608044089359144025 * 741115288361278573554729257191449952000821998743690069650457929282796875 := rfl
  have hBridge23 : ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH2) = N3.frac (4910088553663421150582662730284212169040292208990223175010606539784665266397367686362848846624) (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 + (4910088553663421150582662730284212169040292208990223175010606539784665266397367686362848846624 : Int) * 3) * (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 : Int) = (214004800645729625424799796178021905485428162301564829275238833188998231721340050089998830487249 : Int) * 3 * 627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH2)) = N3.frac (214004800645729625424799796178021905485428162301564829275238833188998231721340050089998830487249) (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214004800645729625424799796178021905485428162301564829275238833188998231721340050089998830487249 : Int) * 627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 = (214004800645729625424799796178021905485428162301564829275238833188998231721340050089998830487249 : Int) * 627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH2)) = q11EdgeS001G001082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 1 4 q11EdgeS001G001082E2LogH2 q11EdgeS001G001082E2LogH1 q11EdgeS001G001082E2LogH2_exact hBridge32
theorem q11EdgeS001G001082E2LogH0_exact : hsum (q11EdgeS001G001082E2LogY ^ 2) 0 6 = q11EdgeS001G001082E2LogH0 := by
  have hBridge1 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt2 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge6 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge8 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E2LogH0 = N3.frac (537832758151592810037679569944294302239072784737073120088835118284521695734994316807796620389022998791473677209741879364) (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E2LogH1 = N3.frac (214004800645729625424799796178021905485428162301564829275238833188998231721340050089998830487249) (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875) := rfl
  have hInt19 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32223330268844215964761 : Int) * (214004800645729625424799796178021905485428162301564829275238833188998231721340050089998830487249 : Int) * (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 : Int) = (6895947370325511653135873741526240497781337458675602801013630838994631692794076666029449562622848317309886614243832489 : Int) * 846405608044089359144025 * 627284136276198612822651400343213079949163610277723818300684679947640699364828047210907944921875 := rfl
  have hBridge23 : ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH1) = N3.frac (6895947370325511653135873741526240497781337458675602801013630838994631692794076666029449562622848317309886614243832489) (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 + (6895947370325511653135873741526240497781337458675602801013630838994631692794076666029449562622848317309886614243832489 : Int) * 1) * (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 : Int) = (537832758151592810037679569944294302239072784737073120088835118284521695734994316807796620389022998791473677209741879364 : Int) * 1 * 530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH1)) = N3.frac (537832758151592810037679569944294302239072784737073120088835118284521695734994316807796620389022998791473677209741879364) (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (537832758151592810037679569944294302239072784737073120088835118284521695734994316807796620389022998791473677209741879364 : Int) * 530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 = (537832758151592810037679569944294302239072784737073120088835118284521695734994316807796620389022998791473677209741879364 : Int) * 530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082E2LogY ^ 2) * q11EdgeS001G001082E2LogH1)) = q11EdgeS001G001082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 0 5 q11EdgeS001G001082E2LogH1 q11EdgeS001G001082E2LogH0 q11EdgeS001G001082E2LogH1_exact hBridge32
theorem q11EdgeS001G001082E2LogP0_exact : (q11EdgeS001G001082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082E2LogP0 := by
  have hBridge1 : q11EdgeS001G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082E2LogP1_exact : (q11EdgeS001G001082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082E2LogP1 := by
  have hBridge1 : q11EdgeS001G001082E2LogP1 = N3.frac (32223330268844215964761) (846405608044089359144025) := rfl
  have hBridge2 : q11EdgeS001G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt4 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge8 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge10 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32223330268844215964761 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 1 * 846405608044089359144025 := rfl
  have hBridge15 : (q11EdgeS001G001082E2LogP0 * (q11EdgeS001G001082E2LogY ^ 2)) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32223330268844215964761 : Int) * 846405608044089359144025 = (32223330268844215964761 : Int) * 846405608044089359144025 := rfl
  have hBridge19 : (q11EdgeS001G001082E2LogP0 * (q11EdgeS001G001082E2LogY ^ 2)) = q11EdgeS001G001082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 0 q11EdgeS001G001082E2LogP0 q11EdgeS001G001082E2LogP1 q11EdgeS001G001082E2LogP0_exact hBridge19
theorem q11EdgeS001G001082E2LogP2_exact : (q11EdgeS001G001082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082E2LogP2 := by
  have hBridge1 : q11EdgeS001G001082E2LogP2 = N3.frac (1038343013615011851524736605967053345993787121) (716402453328484625667201550974130820880693200625) := rfl
  have hBridge2 : q11EdgeS001G001082E2LogP1 = N3.frac (32223330268844215964761) (846405608044089359144025) := rfl
  have hBridge3 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt4 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge8 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge10 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge9.trans hBridge8
  have hInt11 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716402453328484625667201550974130820880693200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32223330268844215964761 : Int) * (32223330268844215964761 : Int) * (716402453328484625667201550974130820880693200625 : Int) = (1038343013615011851524736605967053345993787121 : Int) * 846405608044089359144025 * 846405608044089359144025 := rfl
  have hBridge15 : (q11EdgeS001G001082E2LogP1 * (q11EdgeS001G001082E2LogY ^ 2)) = N3.frac (1038343013615011851524736605967053345993787121) (716402453328484625667201550974130820880693200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716402453328484625667201550974130820880693200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716402453328484625667201550974130820880693200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1038343013615011851524736605967053345993787121 : Int) * 716402453328484625667201550974130820880693200625 = (1038343013615011851524736605967053345993787121 : Int) * 716402453328484625667201550974130820880693200625 := rfl
  have hBridge19 : (q11EdgeS001G001082E2LogP1 * (q11EdgeS001G001082E2LogY ^ 2)) = q11EdgeS001G001082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 1 q11EdgeS001G001082E2LogP1 q11EdgeS001G001082E2LogP2 q11EdgeS001G001082E2LogP1_exact hBridge19
theorem q11EdgeS001G001082E2LogP3_exact : (q11EdgeS001G001082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082E2LogP3 := by
  have hBridge1 : q11EdgeS001G001082E2LogP3 = N3.frac (33458869860063533243407608414253143897395165725936376556667071643081) (606367054113773378362960301338459051637036180790291875168556487595015625) := rfl
  have hBridge2 : q11EdgeS001G001082E2LogP2 = N3.frac (1038343013615011851524736605967053345993787121) (716402453328484625667201550974130820880693200625) := rfl
  have hBridge3 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt4 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge8 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge10 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge9.trans hBridge8
  have hInt11 : (716402453328484625667201550974130820880693200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606367054113773378362960301338459051637036180790291875168556487595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1038343013615011851524736605967053345993787121 : Int) * (32223330268844215964761 : Int) * (606367054113773378362960301338459051637036180790291875168556487595015625 : Int) = (33458869860063533243407608414253143897395165725936376556667071643081 : Int) * 716402453328484625667201550974130820880693200625 * 846405608044089359144025 := rfl
  have hBridge15 : (q11EdgeS001G001082E2LogP2 * (q11EdgeS001G001082E2LogY ^ 2)) = N3.frac (33458869860063533243407608414253143897395165725936376556667071643081) (606367054113773378362960301338459051637036180790291875168556487595015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606367054113773378362960301338459051637036180790291875168556487595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606367054113773378362960301338459051637036180790291875168556487595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33458869860063533243407608414253143897395165725936376556667071643081 : Int) * 606367054113773378362960301338459051637036180790291875168556487595015625 = (33458869860063533243407608414253143897395165725936376556667071643081 : Int) * 606367054113773378362960301338459051637036180790291875168556487595015625 := rfl
  have hBridge19 : (q11EdgeS001G001082E2LogP2 * (q11EdgeS001G001082E2LogY ^ 2)) = q11EdgeS001G001082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 2 q11EdgeS001G001082E2LogP2 q11EdgeS001G001082E2LogP3 q11EdgeS001G001082E2LogP2_exact hBridge19
theorem q11EdgeS001G001082E2LogP4_exact : (q11EdgeS001G001082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082E2LogP4 := by
  have hBridge1 : q11EdgeS001G001082E2LogP4 = N3.frac (1078156213923104687264046880458332563943699549312058654768874525930307755149552331865468641) (513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625) := rfl
  have hBridge2 : q11EdgeS001G001082E2LogP3 = N3.frac (33458869860063533243407608414253143897395165725936376556667071643081) (606367054113773378362960301338459051637036180790291875168556487595015625) := rfl
  have hBridge3 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt4 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge8 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge10 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge9.trans hBridge8
  have hInt11 : (606367054113773378362960301338459051637036180790291875168556487595015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33458869860063533243407608414253143897395165725936376556667071643081 : Int) * (32223330268844215964761 : Int) * (513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625 : Int) = (1078156213923104687264046880458332563943699549312058654768874525930307755149552331865468641 : Int) * 606367054113773378362960301338459051637036180790291875168556487595015625 * 846405608044089359144025 := rfl
  have hBridge15 : (q11EdgeS001G001082E2LogP3 * (q11EdgeS001G001082E2LogY ^ 2)) = N3.frac (1078156213923104687264046880458332563943699549312058654768874525930307755149552331865468641) (513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1078156213923104687264046880458332563943699549312058654768874525930307755149552331865468641 : Int) * 513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625 = (1078156213923104687264046880458332563943699549312058654768874525930307755149552331865468641 : Int) * 513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625 := rfl
  have hBridge19 : (q11EdgeS001G001082E2LogP3 * (q11EdgeS001G001082E2LogY ^ 2)) = q11EdgeS001G001082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 3 q11EdgeS001G001082E2LogP3 q11EdgeS001G001082E2LogP4 q11EdgeS001G001082E2LogP3_exact hBridge19
theorem q11EdgeS001G001082E2LogP5_exact : (q11EdgeS001G001082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082E2LogP5 := by
  have hBridge1 : q11EdgeS001G001082E2LogP5 = N3.frac (34741783762650858981948396875470983947272322798576331265515237546790961986448113794613756051223189639623206559801) (434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625) := rfl
  have hBridge2 : q11EdgeS001G001082E2LogP4 = N3.frac (1078156213923104687264046880458332563943699549312058654768874525930307755149552331865468641) (513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625) := rfl
  have hBridge3 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt4 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge8 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge10 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge9.trans hBridge8
  have hInt11 : (513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1078156213923104687264046880458332563943699549312058654768874525930307755149552331865468641 : Int) * (32223330268844215964761 : Int) * (434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625 : Int) = (34741783762650858981948396875470983947272322798576331265515237546790961986448113794613756051223189639623206559801 : Int) * 513232475135071592309442054826265247231133862954501305882378374502615117662132038627106500390625 * 846405608044089359144025 := rfl
  have hBridge15 : (q11EdgeS001G001082E2LogP4 * (q11EdgeS001G001082E2LogY ^ 2)) = N3.frac (34741783762650858981948396875470983947272322798576331265515237546790961986448113794613756051223189639623206559801) (434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34741783762650858981948396875470983947272322798576331265515237546790961986448113794613756051223189639623206559801 : Int) * 434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625 = (34741783762650858981948396875470983947272322798576331265515237546790961986448113794613756051223189639623206559801 : Int) * 434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625 := rfl
  have hBridge19 : (q11EdgeS001G001082E2LogP4 * (q11EdgeS001G001082E2LogY ^ 2)) = q11EdgeS001G001082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 4 q11EdgeS001G001082E2LogP4 q11EdgeS001G001082E2LogP5 q11EdgeS001G001082E2LogP4_exact hBridge19
theorem q11EdgeS001G001082E2LogP6_exact : (q11EdgeS001G001082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082E2LogP6 := by
  have hBridge1 : q11EdgeS001G001082E2LogP6 = N3.frac (1119495972312667920645921782205691711935625409963339610522265431633336145962061133902470352129336929808119770829401880595074785055172561) (367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625) := rfl
  have hBridge2 : q11EdgeS001G001082E2LogP5 = N3.frac (34741783762650858981948396875470983947272322798576331265515237546790961986448113794613756051223189639623206559801) (434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625) := rfl
  have hBridge3 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hInt4 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge8 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge10 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge9.trans hBridge8
  have hInt11 : (434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34741783762650858981948396875470983947272322798576331265515237546790961986448113794613756051223189639623206559801 : Int) * (32223330268844215964761 : Int) * (367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625 : Int) = (1119495972312667920645921782205691711935625409963339610522265431633336145962061133902470352129336929808119770829401880595074785055172561 : Int) * 434402845184673244132808478711355686879238456864143423235490307909976688761800196479627685221600123115224919578134765625 * 846405608044089359144025 := rfl
  have hBridge15 : (q11EdgeS001G001082E2LogP5 * (q11EdgeS001G001082E2LogY ^ 2)) = N3.frac (1119495972312667920645921782205691711935625409963339610522265431633336145962061133902470352129336929808119770829401880595074785055172561) (367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1119495972312667920645921782205691711935625409963339610522265431633336145962061133902470352129336929808119770829401880595074785055172561 : Int) * 367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625 = (1119495972312667920645921782205691711935625409963339610522265431633336145962061133902470352129336929808119770829401880595074785055172561 : Int) * 367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625 := rfl
  have hBridge19 : (q11EdgeS001G001082E2LogP5 * (q11EdgeS001G001082E2LogY ^ 2)) = q11EdgeS001G001082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2LogY ^ 2) 5 q11EdgeS001G001082E2LogP5 q11EdgeS001G001082E2LogP6 q11EdgeS001G001082E2LogP5_exact hBridge19
def q11EdgeS001G001082E2LogPositive : QI := ⟨((-1958887260479 : Rat) / 1099511627776), ((-1958887257761 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082E2LogPositive_exact : logPos q11EdgeS001G001082E2LogArgument q11EdgeS001G001082E2LogK = q11EdgeS001G001082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082E2LogArgument q11EdgeS001G001082E2LogK q11EdgeS001G001082E2LogDown q11EdgeS001G001082E2LogUp q11EdgeS001G001082E2LogY q11EdgeS001G001082E2LogH0 q11EdgeS001G001082E2LogP6 q11EdgeS001G001082E2LogPositive
    q11EdgeS001G001082E2LogDown_exact q11EdgeS001G001082E2LogUp_exact q11EdgeS001G001082E2LogY_exact q11EdgeS001G001082E2LogH0_exact q11EdgeS001G001082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E2LogDown = N3.frac (370247233957) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G001082E2LogUp = N3.frac (740494467915) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082E2LogY = N3.frac (-179508579931) (920003047845) := rfl
  have hBridge7 : q11EdgeS001G001082E2LogH0 = N3.frac (537832758151592810037679569944294302239072784737073120088835118284521695734994316807796620389022998791473677209741879364) (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875) := rfl
  have hBridge8 : q11EdgeS001G001082E2LogP6 = N3.frac (1119495972312667920645921782205691711935625409963339610522265431633336145962061133902470352129336929808119770829401880595074785055172561) (367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (370247233957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370247233956 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (920003047845 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920003047844 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-179508579931 : Int) * 1 < (0 : Int) * 920003047845 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179508579930 rfl
  have hBridge16 : q11EdgeS001G001082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082E2LogY) = N3.frac (179508579931) (920003047845) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-179508579931) (920003047845))
  have hInt18 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-179508579931 : Int) * (537832758151592810037679569944294302239072784737073120088835118284521695734994316807796620389022998791473677209741879364 : Int) * (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 : Int) = (-96545594656165389755613702203111058970870469250301646996458220651256902418948889112523096395094599293556568986687443203690753443884 : Int) * 920003047845 * 530936810781267298384543696202768061741291447278397517287821487445527064042200240141767170826400150474163790595498046875 := rfl
  have hBridge22 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0) = N3.frac (-96545594656165389755613702203111058970870469250301646996458220651256902418948889112523096395094599293556568986687443203690753443884) (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-96545594656165389755613702203111058970870469250301646996458220651256902418948889112523096395094599293556568986687443203690753443884 : Int) * (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 : Int) = (-193091189312330779511227404406222117941740938500603293992916441302513804837897778225046192790189198587113137973374886407381506887768 : Int) * 1 * 488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) = N3.frac (-193091189312330779511227404406222117941740938500603293992916441302513804837897778225046192790189198587113137973374886407381506887768) (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338267644604157106013317144750770346034841135249977079020915211486932190080405639746086113408281933141053747336301325808673634525609007453723205821533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179508579931 : Int) * (1119495972312667920645921782205691711935625409963339610522265431633336145962061133902470352129336929808119770829401880595074785055172561 : Int) * (338267644604157106013317144750770346034841135249977079020915211486932190080405639746086113408281933141053747336301325808673634525609007453723205821533203125 : Int) = (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291 : Int) * 920003047845 * 367681004314615772536095542907228667339656008060990424316908053609027758775213255985043397471400181436269301858794567381462406274262343994140625 := rfl
  have hBridge32 : ((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) = N3.frac (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291) (338267644604157106013317144750770346034841135249977079020915211486932190080405639746086113408281933141053747336301325808673634525609007453723205821533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (920003047845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-179508579931 : Int) * (-179508579931 : Int) * (846405608044089359144025 : Int) = (32223330268844215964761 : Int) * 920003047845 * 920003047845 := rfl
  have hBridge37 : (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) = N3.frac (32223330268844215964761) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082E2LogY ^ 2) = (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogY) := pow_two q11EdgeS001G001082E2LogY
  have hBridge39 : (q11EdgeS001G001082E2LogY ^ 2) = N3.frac (32223330268844215964761) (846405608044089359144025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 846405608044089359144025 - (32223330268844215964761 : Int) * 1) * (846405608044089359144025 : Int) = (814182277775245143179264 : Int) * 1 * 846405608044089359144025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2)) = N3.frac (814182277775245143179264) (846405608044089359144025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (338267644604157106013317144750770346034841135249977079020915211486932190080405639746086113408281933141053747336301325808673634525609007453723205821533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (846405608044089359144025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (325389528098605803481007730835877598184354541516209176561963477217064694036952238183283242618333095305854673665277672205070530426920761650524979200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (814182277775245143179264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291 : Int) * 846405608044089359144025 * (325389528098605803481007730835877598184354541516209176561963477217064694036952238183283242618333095305854673665277672205070530426920761650524979200000000000 : Int) = (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291 : Int) * 338267644604157106013317144750770346034841135249977079020915211486932190080405639746086113408281933141053747336301325808673634525609007453723205821533203125 * (814182277775245143179264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))) = N3.frac (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291) (325389528098605803481007730835877598184354541516209176561963477217064694036952238183283242618333095305854673665277672205070530426920761650524979200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (325389528098605803481007730835877598184354541516209176561963477217064694036952238183283242618333095305854673665277672205070530426920761650524979200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291 : Int) * (162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000 : Int) = (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291 : Int) * 1 * 325389528098605803481007730835877598184354541516209176561963477217064694036952238183283242618333095305854673665277672205070530426920761650524979200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2)))) = N3.frac (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291) (162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G001082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G001082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G001082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G001082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((740494467915 : Int) * 549755813888 - (370247233957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G001082E2LogUp - q11EdgeS001G001082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (740494467914 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (370247233957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (740494467914 : Int) = (1 : Int) * 1099511627776 * (370247233957 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082E2LogUp - q11EdgeS001G001082E2LogDown) / q11EdgeS001G001082E2LogDown) = N3.frac (1) (740494467914) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (357928480908466383829108503919465358002789995667830094218159824938771163440647462001611566880166404836440141031805439425577583469612837815577477120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-193091189312330779511227404406222117941740938500603293992916441302513804837897778225046192790189198587113137973374886407381506887768 : Int) * 162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000 - (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291 : Int) * 488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375) * (357928480908466383829108503919465358002789995667830094218159824938771163440647462001611566880166404836440141031805439425577583469612837815577477120000000000 : Int) = (-141490282341490181352561936059245376800198965531879648745907548460135193036248102885442500244422923733935236734536146166033993836049137474286817310183799717 : Int) * 488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 * 162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) = N3.frac (-141490282341490181352561936059245376800198965531879648745907548460135193036248102885442500244422923733935236734536146166033993836049137474286817310183799717) (357928480908466383829108503919465358002789995667830094218159824938771163440647462001611566880166404836440141031805439425577583469612837815577477120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (357928480908466383829108503919465358002789995667830094218159824938771163440647462001611566880166404836440141031805439425577583469612837815577477120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-141490282341490181352561936059245376800198965531879648745907548460135193036248102885442500244422923733935236734536146166033993836049137474286817310183799717 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 357928480908466383829108503919465358002789995667830094218159824938771163440647462001611566880166404836440141031805439425577583469612837815577477120000000000) * (17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 : Int) = (-31136939311968044603909281685982496217744521097198521243252301106573251669164538000074673413020409154438187680247600603633473957962091710943884713246387021954122609 : Int) * 357928480908466383829108503919465358002789995667830094218159824938771163440647462001611566880166404836440141031805439425577583469612837815577477120000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) + ((q11EdgeS001G001082E2LogK : Rat) * L2.hi)) = N3.frac (-31136939311968044603909281685982496217744521097198521243252301106573251669164538000074673413020409154438187680247600603633473957962091710943884713246387021954122609) (17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-193091189312330779511227404406222117941740938500603293992916441302513804837897778225046192790189198587113137973374886407381506887768 : Int) * 162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000 + (200959132228321112357128015390244384155140440630878792255134492889550937441622133948640093163566794314491004374751089647722699897999087911266473291 : Int) * 488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375) * (1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000 : Int) = (-707451407286349997739745208439410545415618376246308549850204312687717121611119890711525554352032569071206708753878634585645996930346289615454152503056586183 : Int) * 488463484131869970145409245346128369927611269382556846132276846550166302331258726630216712044650905825797309275596550660744677734375 * 162694764049302901740503865417938799092177270758104588280981738608532347018476119091641621309166547652927336832638836102535265213460380825262489600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) = N3.frac (-707451407286349997739745208439410545415618376246308549850204312687717121611119890711525554352032569071206708753878634585645996930346289615454152503056586183) (1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (740494467914 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-707451407286349997739745208439410545415618376246308549850204312687717121611119890711525554352032569071206708753878634585645996930346289615454152503056586183 : Int) * 740494467914 + (1 : Int) * 1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000) * (1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000 : Int) = (-707451407283933176977283849302400463923179470141795023756816517500134235426984367866486700834653693477911371231916755821080062629699281585133922103056586183 : Int) * 1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000 * 740494467914 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) + ((q11EdgeS001G001082E2LogUp - q11EdgeS001G001082E2LogDown) / q11EdgeS001G001082E2LogDown)) = N3.frac (-707451407283933176977283849302400463923179470141795023756816517500134235426984367866486700834653693477911371231916755821080062629699281585133922103056586183) (1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-707451407283933176977283849302400463923179470141795023756816517500134235426984367866486700834653693477911371231916755821080062629699281585133922103056586183 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000) * (17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 : Int) = (-31136939268769629273937552039469692663876294119104792009338735435116024806894638148413408647181860328151264554177623659713021731781774716993143108924526272147913871 : Int) * 1789642404542331919145542519597326790013949978339150471090799124693855817203237310008057834400832024182200705159027197127887917348064189077887385600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) + ((q11EdgeS001G001082E2LogUp - q11EdgeS001G001082E2LogDown) / q11EdgeS001G001082E2LogDown)) + ((q11EdgeS001G001082E2LogK : Rat) * L2.lo)) = N3.frac (-31136939268769629273937552039469692663876294119104792009338735435116024806894638148413408647181860328151264554177623659713021731781774716993143108924526272147913871) (17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1958887260479 : Int) * 17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 ≤ (-31136939311968044603909281685982496217744521097198521243252301106573251669164538000074673413020409154438187680247600603633473957962091710943884713246387021954122609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517522910423894416521365672057562786725869677345828218394930854294228928177880833099052196123009250618017526949995599729503220045316003155392140341601784526012416 rfl
  have hInt115 : (-31136939311968044603909281685982496217744521097198521243252301106573251669164538000074673413020409154438187680247600603633473957962091710943884713246387021954122609 : Int) * 1099511627776 < ((-1958887260479 : Int)+1) * 17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16959453696434815731384322995885081647004110579872438100851154347794206786697483522448387592947615985536286234368629372222527222806873343308351859658398215473987583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) + ((q11EdgeS001G001082E2LogK : Rat) * L2.hi))) = N3.frac (-1958887260479) 1099511627776 := root129_rdn_cert (-1958887260479 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1958887257761 : Int)-1) * 17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 < (-31136939268769629273937552039469692663876294119104792009338735435116024806894638148413408647181860328151264554177623659713021731781774716993143108924526272147913871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12732038876237046256254972410864582433243234293818293138991366073304935760391087264763442891623346987153509317012241071626050901101908191457773780970047854140719103 rfl
  have hInt119 : (-31136939268769629273937552039469692663876294119104792009338735435116024806894638148413408647181860328151264554177623659713021731781774716993143108924526272147913871 : Int) * 1099511627776 ≤ (-1958887257761 : Int) * 17476976606858710147905688667942644433729980257218266319246085202088435714875364355547439789070625236154303761318624971952030442852189346463744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4744937730621663891650716257078062000486745963399973180254719128783499954484277090783996897447278249000794444306383900325979541750281155005970219029952145859280896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) + ((q11EdgeS001G001082E2LogUp - q11EdgeS001G001082E2LogDown) / q11EdgeS001G001082E2LogDown)) + ((q11EdgeS001G001082E2LogK : Rat) * L2.lo))) = N3.frac (-1958887257761) 1099511627776 := root129_rup_cert (-1958887257761 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082E2LogPositive.lo = N3.frac (-1958887260479) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G001082E2LogPositive.hi = N3.frac (-1958887257761) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1958887260479 : Int) * 1099511627776 = (-1958887260479 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) + ((q11EdgeS001G001082E2LogK : Rat) * L2.hi))) = q11EdgeS001G001082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1958887257761 : Int) * 1099511627776 = (-1958887257761 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082E2LogY * q11EdgeS001G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E2LogY) * q11EdgeS001G001082E2LogP6) / ((1 : Rat) - (q11EdgeS001G001082E2LogY ^ 2))))) + ((q11EdgeS001G001082E2LogUp - q11EdgeS001G001082E2LogDown) / q11EdgeS001G001082E2LogDown)) + ((q11EdgeS001G001082E2LogK : Rat) * L2.lo))) = q11EdgeS001G001082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082E2LogValue : QI := ⟨((-1958887260479 : Rat) / 1099511627776), ((-1958887257761 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082E2LogValue_exact : logI q11EdgeS001G001082E2LogArgument = q11EdgeS001G001082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082E2LogArgument q11EdgeS001G001082E2LogK q11EdgeS001G001082E2LogPositive q11EdgeS001G001082E2LogValue q11EdgeS001G001082E2LogK_exact q11EdgeS001G001082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E2LogArgument = N3.frac (6748420809713254273311155360457447932081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (6748420809713254273311155360457447932081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6748420809713254273311155360457447932080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082E2LogPositive.lo = N3.frac (-1958887260479) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082E2LogPositive.hi = N3.frac (-1958887257761) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G001082E2LogValue.lo = N3.frac (-1958887260479) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082E2LogValue.hi = N3.frac (-1958887257761) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1958887260479 : Int) * 1099511627776 = (-1958887260479 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082E2LogPositive.lo = q11EdgeS001G001082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1958887257761 : Int) * 1099511627776 = (-1958887257761 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G001082E2LogPositive.hi = q11EdgeS001G001082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082E2AtanMagnitude : Rat := ((80844008226131774009 : Rat) / 14583111590000000000)
def q11EdgeS001G001082E2AtanReduced : Rat := ((14583111590000000000 : Rat) / 80844008226131774009)
def q11EdgeS001G001082E2AtanRatio : Rat := ((-1324209521537163177 : Rat) / 19879949676148652708)
def q11EdgeS001G001082E2AtanDown : Rat := ((-73238805443 : Rat) / 1099511627776)
def q11EdgeS001G001082E2AtanUp : Rat := ((-36619402721 : Rat) / 549755813888)
def q11EdgeS001G001082E2AtanIndex : Nat := 1
theorem q11EdgeS001G001082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082E2AtanArgument = q11EdgeS001G001082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082E2AtanArgument = N3.frac (80844008226131774009) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (80844008226131774009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80844008226131774009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082E2AtanMagnitude = N3.frac (80844008226131774009) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80844008226131774009 : Int) * 14583111590000000000 = (80844008226131774009 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082E2AtanArgument = q11EdgeS001G001082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082E2AtanMagnitude = q11EdgeS001G001082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G001082E2AtanMagnitude = N3.frac (80844008226131774009) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (80844008226131774009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66260896636131774008 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (80844008226131774009 : Int) = (14583111590000000000 : Int) * 1 * (80844008226131774009 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082E2AtanMagnitude) = N3.frac (14583111590000000000) (80844008226131774009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082E2AtanReduced = N3.frac (14583111590000000000) (80844008226131774009) := rfl
  have hInt14 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 80844008226131774009 = (14583111590000000000 : Int) * 80844008226131774009 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082E2AtanMagnitude) = q11EdgeS001G001082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082E2AtanIndex_exact : atIdx q11EdgeS001G001082E2AtanReduced = q11EdgeS001G001082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G001082E2AtanReduced = N3.frac (14583111590000000000) (80844008226131774009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (80844008226131774009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80844008226131774008 rfl
  have hInt12 : (1 : Int) * 80844008226131774009 ≤ (14583111590000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35820884493868225991 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G001082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (80844008226131774009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80844008226131774008 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (14583111590000000000 : Int) * 8 < (3 : Int) * 80844008226131774009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125867131958395322026 rfl
  have hBridge25 : q11EdgeS001G001082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G001082E2AtanIndex]
theorem q11EdgeS001G001082E2AtanRatio_exact : (q11EdgeS001G001082E2AtanReduced - (q11EdgeS001G001082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082E2AtanReduced * ((q11EdgeS001G001082E2AtanIndex : Rat) / 4)) = q11EdgeS001G001082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G001082E2AtanReduced = N3.frac (14583111590000000000) (80844008226131774009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G001082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G001082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G001082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (323376032904527096036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 4 - (1 : Int) * 80844008226131774009) * (323376032904527096036 : Int) = (-22511561866131774009 : Int) * 80844008226131774009 * 4 := rfl
  have hBridge16 : (q11EdgeS001G001082E2AtanReduced - ((q11EdgeS001G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-22511561866131774009) (323376032904527096036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (1 : Int) * (80844008226131774009 : Int) = (3645777897500000000 : Int) * 80844008226131774009 * 4 := rfl
  have hBridge22 : (q11EdgeS001G001082E2AtanReduced * ((q11EdgeS001G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (3645777897500000000) (80844008226131774009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 80844008226131774009 + (3645777897500000000 : Int) * 1) * (80844008226131774009 : Int) = (84489786123631774009 : Int) * 1 * 80844008226131774009 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082E2AtanReduced * ((q11EdgeS001G001082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (84489786123631774009) (80844008226131774009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (323376032904527096036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80844008226131774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19879949676148652708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84489786123631774009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-22511561866131774009 : Int) * 80844008226131774009 * (19879949676148652708 : Int) = (-1324209521537163177 : Int) * 323376032904527096036 * (84489786123631774009 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082E2AtanReduced - ((q11EdgeS001G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082E2AtanReduced * ((q11EdgeS001G001082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1324209521537163177) (19879949676148652708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082E2AtanRatio = N3.frac (-1324209521537163177) (19879949676148652708) := rfl
  have hInt35 : (19879949676148652708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19879949676148652708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1324209521537163177 : Int) * 19879949676148652708 = (-1324209521537163177 : Int) * 19879949676148652708 := rfl
  have hBridge38 : ((q11EdgeS001G001082E2AtanReduced - ((q11EdgeS001G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082E2AtanReduced * ((q11EdgeS001G001082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082E2AtanDown_exact : rdn q11EdgeS001G001082E2AtanRatio = q11EdgeS001G001082E2AtanDown := by
  have hBridge1 : q11EdgeS001G001082E2AtanRatio = N3.frac (-1324209521537163177) (19879949676148652708) := rfl
  have hInt2 : 0 < (19879949676148652708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-73238805443 : Int) * 19879949676148652708 ≤ (-1324209521537163177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6277618807189485292 rfl
  have hInt4 : (-1324209521537163177 : Int) * 1099511627776 < ((-73238805443 : Int)+1) * 19879949676148652708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13602330868959167415 rfl
  have hBridge5 : (rdn q11EdgeS001G001082E2AtanRatio) = N3.frac (-73238805443) 1099511627776 := root129_rdn_cert (-73238805443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73238805443 : Int) * 1099511627776 = (-73238805443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082E2AtanRatio) = q11EdgeS001G001082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082E2AtanUp_exact : rup q11EdgeS001G001082E2AtanRatio = q11EdgeS001G001082E2AtanUp := by
  have hBridge1 : q11EdgeS001G001082E2AtanRatio = N3.frac (-1324209521537163177) (19879949676148652708) := rfl
  have hInt2 : 0 < (19879949676148652708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-73238805442 : Int)-1) * 19879949676148652708 < (-1324209521537163177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6277618807189485291 rfl
  have hInt4 : (-1324209521537163177 : Int) * 1099511627776 ≤ (-73238805442 : Int) * 19879949676148652708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13602330868959167416 rfl
  have hBridge5 : (rup q11EdgeS001G001082E2AtanRatio) = N3.frac (-73238805442) 1099511627776 := root129_rup_cert (-73238805442 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082E2AtanUp = N3.frac (-36619402721) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73238805442 : Int) * 549755813888 = (-36619402721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082E2AtanRatio) = q11EdgeS001G001082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082E2AtanH0 : Rat := ((8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082E2AtanH1 : Rat := ((2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082E2AtanH2 : Rat := ((1220557864720224072693062023608494972972328109103423399882682768590027737213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082E2AtanH3 : Rat := ((144191161700128834816794966270442783958963184320239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082E2AtanH4 : Rat := ((13249908712156462463931695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082E2AtanP1 : Rat := ((5363922622717606426249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082E2AtanP2 : Rat := ((28771665902501725571414130392749861476210001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082E2AtanP3 : Rat := ((154328989627701784532068603099986958303930462060275480350642716249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082E2AtanP4 : Rat := ((827808758805180434634686531233136950557302600927015689854010527010404625895687052420001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082E2AtanP5 : Rat := ((4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082E2AtanP6 : Rat := ((23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082E2AtanH6_exact : hsum (-q11EdgeS001G001082E2AtanDown ^ 2) 6 0 = q11EdgeS001G001082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge8 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (-5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082E2AtanH5_exact : hsum (-q11EdgeS001G001082E2AtanDown ^ 2) 5 1 = q11EdgeS001G001082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge8 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (-5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5363922622717606426249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH6)) = q11EdgeS001G001082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E2AtanDown ^ 2) 5 0 q11EdgeS001G001082E2AtanH6 q11EdgeS001G001082E2AtanH5 q11EdgeS001G001082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8190bba0e52094e : q11EdgeS001G001082E2AtanH4 = N3.frac (13249908712156462463931695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanH4_exact : hsum (-q11EdgeS001G001082E2AtanDown ^ 2) 4 2 = q11EdgeS001G001082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge8 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (-5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E2AtanH4 = N3.frac (13249908712156462463931695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8190bba0e52094e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5363922622717606426249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5363922622717606426249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH5) = N3.frac (-5363922622717606426249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5363922622717606426249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249908712156462463931695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH5)) = N3.frac (13249908712156462463931695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249908712156462463931695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249908712156462463931695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH5)) = q11EdgeS001G001082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E2AtanDown ^ 2) 4 1 q11EdgeS001G001082E2AtanH5 q11EdgeS001G001082E2AtanH4 q11EdgeS001G001082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3048a2f36acfd026 : q11EdgeS001G001082E2AtanH3 = N3.frac (144191161700128834816794966270442783958963184320239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanH3_exact : hsum (-q11EdgeS001G001082E2AtanDown ^ 2) 3 3 = q11EdgeS001G001082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge8 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (-5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E2AtanH3 = N3.frac (144191161700128834816794966270442783958963184320239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3048a2f36acfd026
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E2AtanH4 = N3.frac (13249908712156462463931695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8190bba0e52094e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5363922622717606426249 : Int) * (13249908712156462463931695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-71071485090079155052833166924176426710591062055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH4) = N3.frac (-71071485090079155052833166924176426710591062055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-71071485090079155052833166924176426710591062055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144191161700128834816794966270442783958963184320239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH4)) = N3.frac (144191161700128834816794966270442783958963184320239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144191161700128834816794966270442783958963184320239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144191161700128834816794966270442783958963184320239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH4)) = q11EdgeS001G001082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E2AtanDown ^ 2) 3 2 q11EdgeS001G001082E2AtanH4 q11EdgeS001G001082E2AtanH3 q11EdgeS001G001082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e47a6835b32c6a4b : q11EdgeS001G001082E2AtanH2 = N3.frac (1220557864720224072693062023608494972972328109103423399882682768590027737213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanH2_exact : hsum (-q11EdgeS001G001082E2AtanDown ^ 2) 2 4 = q11EdgeS001G001082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge8 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (-5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E2AtanH2 = N3.frac (1220557864720224072693062023608494972972328109103423399882682768590027737213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e47a6835b32c6a4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E2AtanH3 = N3.frac (144191161700128834816794966270442783958963184320239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3048a2f36acfd026
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5363922622717606426249 : Int) * (144191161700128834816794966270442783958963184320239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-773430234239253541632628881269511699223646286276107619118065781151553511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH3) = N3.frac (-773430234239253541632628881269511699223646286276107619118065781151553511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-773430234239253541632628881269511699223646286276107619118065781151553511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220557864720224072693062023608494972972328109103423399882682768590027737213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH3)) = N3.frac (1220557864720224072693062023608494972972328109103423399882682768590027737213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220557864720224072693062023608494972972328109103423399882682768590027737213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220557864720224072693062023608494972972328109103423399882682768590027737213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH3)) = q11EdgeS001G001082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E2AtanDown ^ 2) 2 3 q11EdgeS001G001082E2AtanH3 q11EdgeS001G001082E2AtanH2 q11EdgeS001G001082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_45133ffae8513038 : q11EdgeS001G001082E2AtanH1 = N3.frac (2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanH1_exact : hsum (-q11EdgeS001G001082E2AtanDown ^ 2) 1 5 = q11EdgeS001G001082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge8 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (-5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E2AtanH1 = N3.frac (2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45133ffae8513038
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E2AtanH2 = N3.frac (1220557864720224072693062023608494972972328109103423399882682768590027737213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e47a6835b32c6a4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5363922622717606426249 : Int) * (1220557864720224072693062023608494972972328109103423399882682768590027737213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6546977942908705771759278245922472484758141469098491131818029678010974050674744805607205037304037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH2) = N3.frac (-6546977942908705771759278245922472484758141469098491131818029678010974050674744805607205037304037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6546977942908705771759278245922472484758141469098491131818029678010974050674744805607205037304037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH2)) = N3.frac (2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH2)) = q11EdgeS001G001082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E2AtanDown ^ 2) 1 4 q11EdgeS001G001082E2AtanH2 q11EdgeS001G001082E2AtanH1 q11EdgeS001G001082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_110fee7b659f8f59 : q11EdgeS001G001082E2AtanH0 = N3.frac (8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanH0_exact : hsum (-q11EdgeS001G001082E2AtanDown ^ 2) 0 6 = q11EdgeS001G001082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge8 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (-5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E2AtanH0 = N3.frac (8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_110fee7b659f8f59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E2AtanH1 = N3.frac (2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45133ffae8513038
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5363922622717606426249 : Int) * (2460518048545742439394490792379910219881365581852835458157015027356652809225965090470914005374441243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13198028424199485635991646866955597655769534615145155332795431074207782995297801050122523450915459527814854305474463387507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH1) = N3.frac (-13198028424199485635991646866955597655769534615145155332795431074207782995297801050122523450915459527814854305474463387507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13198028424199485635991646866955597655769534615145155332795431074207782995297801050122523450915459527814854305474463387507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH1)) = N3.frac (8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082E2AtanDown ^ 2)) * q11EdgeS001G001082E2AtanH1)) = q11EdgeS001G001082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E2AtanDown ^ 2) 0 5 q11EdgeS001G001082E2AtanH1 q11EdgeS001G001082E2AtanH0 q11EdgeS001G001082E2AtanH1_exact hBridge33
theorem q11EdgeS001G001082E2AtanP0_exact : (q11EdgeS001G001082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_88d153f48850bf97 : q11EdgeS001G001082E2AtanP1 = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanP1_exact : (q11EdgeS001G001082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G001082E2AtanP1 = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_88d153f48850bf97
  have hBridge2 : q11EdgeS001G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge10 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5363922622717606426249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E2AtanP0 * (q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5363922622717606426249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5363922622717606426249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E2AtanP0 * (q11EdgeS001G001082E2AtanDown ^ 2)) = q11EdgeS001G001082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2AtanDown ^ 2) 0 q11EdgeS001G001082E2AtanP0 q11EdgeS001G001082E2AtanP1 q11EdgeS001G001082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6fdc043ea8344db4 : q11EdgeS001G001082E2AtanP2 = N3.frac (28771665902501725571414130392749861476210001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanP2_exact : (q11EdgeS001G001082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G001082E2AtanP2 = N3.frac (28771665902501725571414130392749861476210001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fdc043ea8344db4
  have hBridge2 : q11EdgeS001G001082E2AtanP1 = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_88d153f48850bf97
  have hBridge3 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge10 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5363922622717606426249 : Int) * (5363922622717606426249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28771665902501725571414130392749861476210001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E2AtanP1 * (q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (28771665902501725571414130392749861476210001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28771665902501725571414130392749861476210001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28771665902501725571414130392749861476210001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E2AtanP1 * (q11EdgeS001G001082E2AtanDown ^ 2)) = q11EdgeS001G001082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2AtanDown ^ 2) 1 q11EdgeS001G001082E2AtanP1 q11EdgeS001G001082E2AtanP2 q11EdgeS001G001082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_35025de85413926d : q11EdgeS001G001082E2AtanP3 = N3.frac (154328989627701784532068603099986958303930462060275480350642716249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanP3_exact : (q11EdgeS001G001082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G001082E2AtanP3 = N3.frac (154328989627701784532068603099986958303930462060275480350642716249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35025de85413926d
  have hBridge2 : q11EdgeS001G001082E2AtanP2 = N3.frac (28771665902501725571414130392749861476210001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fdc043ea8344db4
  have hBridge3 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge10 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28771665902501725571414130392749861476210001 : Int) * (5363922622717606426249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (154328989627701784532068603099986958303930462060275480350642716249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E2AtanP2 * (q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (154328989627701784532068603099986958303930462060275480350642716249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154328989627701784532068603099986958303930462060275480350642716249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (154328989627701784532068603099986958303930462060275480350642716249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E2AtanP2 * (q11EdgeS001G001082E2AtanDown ^ 2)) = q11EdgeS001G001082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2AtanDown ^ 2) 2 q11EdgeS001G001082E2AtanP2 q11EdgeS001G001082E2AtanP3 q11EdgeS001G001082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ce061d7dca2824e6 : q11EdgeS001G001082E2AtanP4 = N3.frac (827808758805180434634686531233136950557302600927015689854010527010404625895687052420001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanP4_exact : (q11EdgeS001G001082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G001082E2AtanP4 = N3.frac (827808758805180434634686531233136950557302600927015689854010527010404625895687052420001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce061d7dca2824e6
  have hBridge2 : q11EdgeS001G001082E2AtanP3 = N3.frac (154328989627701784532068603099986958303930462060275480350642716249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35025de85413926d
  have hBridge3 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge10 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154328989627701784532068603099986958303930462060275480350642716249 : Int) * (5363922622717606426249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (827808758805180434634686531233136950557302600927015689854010527010404625895687052420001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E2AtanP3 * (q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (827808758805180434634686531233136950557302600927015689854010527010404625895687052420001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (827808758805180434634686531233136950557302600927015689854010527010404625895687052420001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (827808758805180434634686531233136950557302600927015689854010527010404625895687052420001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E2AtanP3 * (q11EdgeS001G001082E2AtanDown ^ 2)) = q11EdgeS001G001082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2AtanDown ^ 2) 3 q11EdgeS001G001082E2AtanP3 q11EdgeS001G001082E2AtanP4 q11EdgeS001G001082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_52ac069169c25fe4 : q11EdgeS001G001082E2AtanP5 = N3.frac (4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanP5_exact : (q11EdgeS001G001082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G001082E2AtanP5 = N3.frac (4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52ac069169c25fe4
  have hBridge2 : q11EdgeS001G001082E2AtanP4 = N3.frac (827808758805180434634686531233136950557302600927015689854010527010404625895687052420001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce061d7dca2824e6
  have hBridge3 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge10 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (827808758805180434634686531233136950557302600927015689854010527010404625895687052420001 : Int) * (5363922622717606426249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E2AtanP4 * (q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E2AtanP4 * (q11EdgeS001G001082E2AtanDown ^ 2)) = q11EdgeS001G001082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2AtanDown ^ 2) 4 q11EdgeS001G001082E2AtanP4 q11EdgeS001G001082E2AtanP5 q11EdgeS001G001082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_75e5d91e9b1dd18d : q11EdgeS001G001082E2AtanP6 = N3.frac (23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanP6_exact : (q11EdgeS001G001082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G001082E2AtanP6 = N3.frac (23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75e5d91e9b1dd18d
  have hBridge2 : q11EdgeS001G001082E2AtanP5 = N3.frac (4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52ac069169c25fe4
  have hBridge3 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73238805443 : Int) * (-73238805443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5363922622717606426249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E2AtanDown ^ 2) = (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanDown) := pow_two q11EdgeS001G001082E2AtanDown
  have hBridge10 : (q11EdgeS001G001082E2AtanDown ^ 2) = N3.frac (5363922622717606426249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4440302128638889909152593333685946790650996654546873358097371306930139265043284342336604995512239644579006249 : Int) * (5363922622717606426249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E2AtanP5 * (q11EdgeS001G001082E2AtanDown ^ 2)) = N3.frac (23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E2AtanP5 * (q11EdgeS001G001082E2AtanDown ^ 2)) = q11EdgeS001G001082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E2AtanDown ^ 2) 5 q11EdgeS001G001082E2AtanP5 q11EdgeS001G001082E2AtanP6 q11EdgeS001G001082E2AtanP5_exact hBridge19
def q11EdgeS001G001082E2AtanSeries : QI := ⟨((-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467 : Rat) / (45045 * 2 ^ 520)), ((-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082E2AtanShifted : QI := ⟨((2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G001082E2AtanPositive : QI := ⟨((20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G001082E2AtanValue : QI := ⟨((1530882711853 : Rat) / 1099511627776), ((1530882711855 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_512659472732a495 : q11EdgeS001G001082E2AtanSeries.lo = N3.frac (-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3739b55688a6061 : q11EdgeS001G001082E2AtanSeries.hi = N3.frac (-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanSeries_exact : atser q11EdgeS001G001082E2AtanRatio = q11EdgeS001G001082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082E2AtanRatio q11EdgeS001G001082E2AtanDown q11EdgeS001G001082E2AtanUp q11EdgeS001G001082E2AtanH0 q11EdgeS001G001082E2AtanP6 q11EdgeS001G001082E2AtanSeries
    q11EdgeS001G001082E2AtanDown_exact q11EdgeS001G001082E2AtanUp_exact q11EdgeS001G001082E2AtanH0_exact q11EdgeS001G001082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E2AtanDown = N3.frac (-73238805443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082E2AtanUp = N3.frac (-36619402721) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G001082E2AtanH0 = N3.frac (8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_110fee7b659f8f59
  have hBridge7 : q11EdgeS001G001082E2AtanP6 = N3.frac (23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75e5d91e9b1dd18d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-73238805443 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73238805442 rfl
  have hBridge11 : q11EdgeS001G001082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-73238805443 : Int) * (8934297799146938777521768284123480546896661037538114316625439239339136227293056938341598625664762126397589636580095601160333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-654337298281545740495949049058247537562159795154572474132423444754376910046389223651921588818657699916108041857642697619721753636092519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanH0) = N3.frac (-654337298281545740495949049058247537562159795154572474132423444754376910046389223651921588818657699916108041857642697619721753636092519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G001082E2AtanDown) = N3.frac (73238805443) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73238805443) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73238805443 : Int) * (23817437039507284994669501494869985412057972485123325838347033438937323627103458418133290563308020108487670259774863498476728630001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1744360637487375950305752912068580524173962033074994472935793250750545865796557272718104610807503959207060235119988496746819454995751171895443 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G001082E2AtanDown) * q11EdgeS001G001082E2AtanP6) = N3.frac (1744360637487375950305752912068580524173962033074994472935793250750545865796557272718104610807503959207060235119988496746819454995751171895443) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1744360637487375950305752912068580524173962033074994472935793250750545865796557272718104610807503959207060235119988496746819454995751171895443 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1744360637487375950305752912068580524173962033074994472935793250750545865796557272718104610807503959207060235119988496746819454995751171895443 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G001082E2AtanDown) * q11EdgeS001G001082E2AtanP6) / (13 : Rat)) = N3.frac (1744360637487375950305752912068580524173962033074994472935793250750545865796557272718104610807503959207060235119988496746819454995751171895443) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-654337298281545740495949049058247537562159795154572474132423444754376910046389223651921588818657699916108041857642697619721753636092519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1744360637487375950305752912068580524173962033074994472935793250750545865796557272718104610807503959207060235119988496746819454995751171895443 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanH0) - (((-q11EdgeS001G001082E2AtanDown) * q11EdgeS001G001082E2AtanP6) / (13 : Rat))) = N3.frac (-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-654337298281545740495949049058247537562159795154572474132423444754376910046389223651921588818657699916108041857642697619721753636092519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1744360637487375950305752912068580524173962033074994472935793250750545865796557272718104610807503959207060235119988496746819454995751171895443 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10283588310182710972775057680719162939962939709700539017017385540231375034526374043090398152431761280990088218656025157166886741702093150023952950993706879355477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanH0) + (((-q11EdgeS001G001082E2AtanDown) * q11EdgeS001G001082E2AtanP6) / (13 : Rat))) = N3.frac (-10283588310182710972775057680719162939962939709700539017017385540231375034526374043090398152431761280990088218656025157166886741702093150023952950993706879355477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36619402721 : Int) * 1099511627776 - (-73238805443 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS001G001082E2AtanUp - q11EdgeS001G001082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10283588310182710972775057680719162939962939709700539017017385540231375034526374043090398152431761280990088218656025157166886741702093150023952950993706879355477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanH0) + (((-q11EdgeS001G001082E2AtanDown) * q11EdgeS001G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G001082E2AtanUp - q11EdgeS001G001082E2AtanDown)) = N3.frac (-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G001082E2AtanSeries.lo = N3.frac (-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_512659472732a495
  have hBridge53 : q11EdgeS001G001082E2AtanSeries.hi = N3.frac (-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3739b55688a6061
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanH0) - (((-q11EdgeS001G001082E2AtanDown) * q11EdgeS001G001082E2AtanP6) / (13 : Rat))) = q11EdgeS001G001082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G001082E2AtanDown * q11EdgeS001G001082E2AtanH0) + (((-q11EdgeS001G001082E2AtanDown) * q11EdgeS001G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G001082E2AtanUp - q11EdgeS001G001082E2AtanDown)) = q11EdgeS001G001082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c091dedc79e9ac8e : q11EdgeS001G001082E2AtanShifted.lo = N3.frac (2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5a61a5081c0be8e : q11EdgeS001G001082E2AtanShifted.hi = N3.frac (2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanShifted_exact : atanS q11EdgeS001G001082E2AtanReduced = q11EdgeS001G001082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082E2AtanReduced q11EdgeS001G001082E2AtanRatio q11EdgeS001G001082E2AtanIndex q11EdgeS001G001082E2AtanSeries q11EdgeS001G001082E2AtanShifted
    q11EdgeS001G001082E2AtanIndex_exact q11EdgeS001G001082E2AtanRatio_exact q11EdgeS001G001082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G001082E2AtanSeries.lo = N3.frac (-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_512659472732a495
  have hBridge9 : q11EdgeS001G001082E2AtanSeries.hi = N3.frac (-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3739b55688a6061
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10283588310182723061194275468234498558830620344963571542574274749943072479573601744373248122573661217455041114658462462094316123222375605482776071549328114775467 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G001082E2AtanSeries.lo) = N3.frac (2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10283588310042091809326073810656578892746906533458093413681041914740924309280049173115261810073442092577593222815130753054522980373767695959479410182085038377557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G001082E2AtanSeries.hi) = N3.frac (2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G001082E2AtanShifted.lo = N3.frac (2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c091dedc79e9ac8e
  have hBridge21 : q11EdgeS001G001082E2AtanShifted.hi = N3.frac (2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5a61a5081c0be8e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G001082E2AtanSeries.lo) = q11EdgeS001G001082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G001082E2AtanSeries.hi) = q11EdgeS001G001082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G001082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_844005a133a69566 : q11EdgeS001G001082E2AtanPositive.lo = N3.frac (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a231b914020f1ee : q11EdgeS001G001082E2AtanPositive.hi = N3.frac (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E2AtanPositive_exact : atanP q11EdgeS001G001082E2AtanMagnitude = q11EdgeS001G001082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082E2AtanMagnitude q11EdgeS001G001082E2AtanReduced q11EdgeS001G001082E2AtanShifted q11EdgeS001G001082E2AtanPositive
    q11EdgeS001G001082E2AtanReduced_exact q11EdgeS001G001082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E2AtanMagnitude = N3.frac (80844008226131774009) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (80844008226131774009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66260896636131774008 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082E2AtanShifted.lo = N3.frac (2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c091dedc79e9ac8e
  have hBridge24 : q11EdgeS001G001082E2AtanShifted.hi = N3.frac (2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5a61a5081c0be8e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2631488041234230416364930759509994061407331193950845432160773769475232832961841177169989830198536855885314526096987083846444393334903288996785549436841982393518461113788004283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082E2AtanShifted.hi) = N3.frac (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2631488041220818775036364545122243151535745964744750739323522626182128340539763409056186052008270576498287873679143558010573130289092859922156831888787257450505518122114222149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082E2AtanShifted.lo) = N3.frac (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082E2AtanPositive.lo = N3.frac (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_844005a133a69566
  have hBridge46 : q11EdgeS001G001082E2AtanPositive.hi = N3.frac (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a231b914020f1ee
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082E2AtanShifted.hi) = q11EdgeS001G001082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082E2AtanShifted.lo) = q11EdgeS001G001082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082E2AtanValue_exact : atanI q11EdgeS001G001082E2AtanArgument = q11EdgeS001G001082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082E2AtanArgument q11EdgeS001G001082E2AtanMagnitude q11EdgeS001G001082E2AtanPositive q11EdgeS001G001082E2AtanValue
    q11EdgeS001G001082E2AtanMagnitude_exact q11EdgeS001G001082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E2AtanArgument = N3.frac (80844008226131774009) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (80844008226131774009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80844008226131774009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082E2AtanPositive.lo = N3.frac (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_844005a133a69566
  have hBridge10 : q11EdgeS001G001082E2AtanPositive.hi = N3.frac (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a231b914020f1ee
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1530882711853 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9333662187988936574296539229073120150615213800131272727972151372701340639282934407712499308330668812989314956702957159559687584543551761639555057694098652872957197164899991552 rfl
  have hInt13 : (20529884937226266513608037868355404395522101619981081125727008557197384321222860475438616117501350495601362299900866010563784822124828806410318222541772961749966458618358007877 : Int) * 1099511627776 < ((1530882711853 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5411325805279234479177873760286800230544650296269712616255334594887694046621922124759190822551366462896854111949637180301331547567388991369163294832245539127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G001082E2AtanPositive.lo) = N3.frac (1530882711853) 1099511627776 := root129_rdn_cert (1530882711853 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1530882711855 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9334929864101907900575632813725225094852602738325222472826944839778703519567628776818201912569978715962352551639561230173548469724596160515719121384419674013317128443444330495 rfl
  have hInt17 : (20529884937239678155010329022709496160661058914133975420470059020972493740366075673390365069121141057650747402973119712779086930513902207184252035750382390458022993372663510971 : Int) * 1099511627776 ≤ (1530882711855 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5410058129166263152898780175634695286307261358075762871400541127810331166337227755653488218312056559923816517013033109687470662386344592492999231141924517986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G001082E2AtanPositive.hi) = N3.frac (1530882711855) 1099511627776 := root129_rup_cert (1530882711855 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082E2AtanValue.lo = N3.frac (1530882711853) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082E2AtanValue.hi = N3.frac (1530882711855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1530882711853 : Int) * 1099511627776 = (1530882711853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082E2AtanPositive.lo) = q11EdgeS001G001082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1530882711855 : Int) * 1099511627776 = (1530882711855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082E2AtanPositive.hi) = q11EdgeS001G001082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082E2 : EV := ⟨⟨((-727992145223 : Rat) / 1099511627776), ((-727992144673 : Rat) / 1099511627776)⟩, ⟨((-1958887260479 : Rat) / 2199023255552), ((-1958887257761 : Rat) / 2199023255552)⟩, ⟨((1530882711853 : Rat) / 1099511627776), ((1530882711855 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082E2AtU_exact : edge q11EdgeS001G001082E2U q11EdgeS001G001082Y = q11EdgeS001G001082E2 := by
  refine q11Edge082_exact q11EdgeS001G001082E2U q11EdgeS001G001082Y q11EdgeS001G001082E2LogArgument q11EdgeS001G001082E2AtanArgument q11EdgeS001G001082E2LogValue q11EdgeS001G001082E2AtanValue q11EdgeS001G001082E2
    q11EdgeS001G001082E2LogArgument_exact q11EdgeS001G001082E2AtanArgument_exact q11EdgeS001G001082E2LogValue_exact q11EdgeS001G001082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E2U = N3.frac (80844008226131774009) (200202768009426205000) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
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
  have hInt17 : 0 < (200202768009426205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200202768009426204999 rfl
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (80844008226131774009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80844008226131774009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082E2LogValue.lo = N3.frac (-1958887260479) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082E2LogValue.hi = N3.frac (-1958887257761) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1958887260479 : Int) * (2199023255552 : Int) = (-1958887260479 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.lo) = N3.frac (-1958887260479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1958887257761 : Int) * (2199023255552 : Int) = (-1958887257761 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.hi) = N3.frac (-1958887257761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082E2AtanValue.lo = N3.frac (1530882711853) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082E2AtanValue.hi = N3.frac (1530882711855) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1958887260479 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4157910516031 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4157910516031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80844008226131774009 : Int) * (-4157910516031 : Int) * (440250542678610211942600540160000 : Int) = (-336142151961529973408766663638279 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.lo) - (1 : Rat))) = N3.frac (-336142151961529973408766663638279) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1530882711853 : Int) * (343945736467664228080156672 : Int) = (34882864715865804181671875 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082E2AtanValue.lo) = N3.frac (34882864715865804181671875) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-336142151961529973408766663638279 : Int) * 343945736467664228080156672 + (34882864715865804181671875 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (-291492085125221744056226663638279 : Int) * 440250542678610211942600540160000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E2AtanValue.lo)) = N3.frac (-291492085125221744056226663638279) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1958887257761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4157910513313 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4157910513313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (80844008226131774009 : Int) * (-4157910513313 : Int) * (440250542678610211942600540160000 : Int) = (-336142151741795959050140501881817 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.hi) - (1 : Rat))) = N3.frac (-336142151741795959050140501881817) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1530882711855 : Int) * (343945736467664228080156672 : Int) = (34882864715911376405390625 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082E2AtanValue.hi) = N3.frac (34882864715911376405390625) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-336142151741795959050140501881817 : Int) * 343945736467664228080156672 + (34882864715911376405390625 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (-291492084905429397251240501881817 : Int) * 440250542678610211942600540160000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E2AtanValue.hi)) = N3.frac (-291492084905429397251240501881817) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-727992145223 : Int) * 440250542678610211942600540160000 ≤ (-291492085125221744056226663638279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338448228117029567099189902442496 rfl
  have hInt80 : (-291492085125221744056226663638279 : Int) * 1099511627776 < ((-727992145223 : Int)+1) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101802314561580644843410637717503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E2AtanValue.lo))) = N3.frac (-727992145223) 1099511627776 := root129_rdn_cert (-727992145223 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-727992144673 : Int)-1) * 440250542678610211942600540160000 < (-291492084905429397251240501881817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305141305817470756613466261291007 rfl
  have hInt84 : (-291492084905429397251240501881817 : Int) * 1099511627776 ≤ (-727992144673 : Int) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135109236861139455329134278868992 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E2AtanValue.hi))) = N3.frac (-727992144673) 1099511627776 := root129_rup_cert (-727992144673 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082E2.g.lo = N3.frac (-727992145223) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-727992145223 : Int) * 1099511627776 = (-727992145223 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E2AtanValue.lo))) = q11EdgeS001G001082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082E2.g.hi = N3.frac (-727992144673) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-727992144673 : Int) * 1099511627776 = (-727992144673 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E2AtanValue.hi))) = q11EdgeS001G001082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082E2.l.lo = N3.frac (-1958887260479) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1958887260479 : Int) * 2199023255552 = (-1958887260479 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.lo) = q11EdgeS001G001082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082E2.l.hi = N3.frac (-1958887257761) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1958887257761 : Int) * 2199023255552 = (-1958887257761 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E2LogValue.hi) = q11EdgeS001G001082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082E2.a.lo = N3.frac (1530882711853) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1530882711853 : Int) * 1099511627776 = (1530882711853 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082E2AtanValue.lo = q11EdgeS001G001082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082E2.a.hi = N3.frac (1530882711855) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1530882711855 : Int) * 1099511627776 = (1530882711855 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082E2AtanValue.hi = q11EdgeS001G001082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082E2_exact : edge (q11EdgeS001G001082X - 2) q11EdgeS001G001082Y = q11EdgeS001G001082E2 := by
  rw [q11EdgeS001G001082E2U_exact]
  exact q11EdgeS001G001082E2AtU_exact

end Li2Lean.P0.Q11Data
end
