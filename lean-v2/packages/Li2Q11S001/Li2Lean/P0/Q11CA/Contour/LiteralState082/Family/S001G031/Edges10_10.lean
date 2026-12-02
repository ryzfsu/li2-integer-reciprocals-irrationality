/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G031.Coordinates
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
def q11EdgeS001G031082F01U : Rat := ((782093509640672957909 : Rat) / 200602689021094205000)
def q11EdgeS001G031082F01LogArgument : Rat := ((612302370121169429043480064357867285652281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082F01AtanArgument : Rat := ((782093509640672957909 : Rat) / 25141843590000000000)
theorem q11EdgeS001G031082F01U_exact : q11EdgeS001G031082X + frequencyEdge 1 = q11EdgeS001G031082F01U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 2 + (3 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (782093509640672957909 : Int) * 200602689021094205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G031082X + frequencyEdge 1) = N3.frac (782093509640672957909) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082F01U = N3.frac (782093509640672957909) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (782093509640672957909 : Int) * 200602689021094205000 = (782093509640672957909 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X + frequencyEdge 1) = q11EdgeS001G031082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082F01LogArgument_exact : q11EdgeS001G031082F01U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082F01LogArgument := by
  have hBridge1 : q11EdgeS001G031082F01U = N3.frac (782093509640672957909) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (782093509640672957909 : Int) * (782093509640672957909 : Int) * (40241438842493829491079455484582025000000 : Int) = (611670257822065404955380064357867285652281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082F01U * q11EdgeS001G031082F01U) = N3.frac (611670257822065404955380064357867285652281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01U ^ 2) = (q11EdgeS001G031082F01U * q11EdgeS001G031082F01U) := pow_two q11EdgeS001G031082F01U
  have hBridge8 : (q11EdgeS001G031082F01U ^ 2) = N3.frac (611670257822065404955380064357867285652281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt10 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5028368718000000 : Int) * (5028368718000000 : Int) * (1609657553699753179643178219383281 : Int) = (25284491964160963524000000000000 : Int) * 40120537804218841 * 40120537804218841 := rfl
  have hBridge14 : (q11EdgeS001G031082Y * q11EdgeS001G031082Y) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G031082Y ^ 2) = (q11EdgeS001G031082Y * q11EdgeS001G031082Y) := pow_two q11EdgeS001G031082Y
  have hBridge16 : (q11EdgeS001G031082Y ^ 2) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := hBridge15.trans hBridge14
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((611670257822065404955380064357867285652281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (612302370121169429043480064357867285652281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082F01U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (612302370121169429043480064357867285652281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082F01LogArgument = N3.frac (612302370121169429043480064357867285652281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (612302370121169429043480064357867285652281 : Int) * 40241438842493829491079455484582025000000 = (612302370121169429043480064357867285652281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082F01U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082F01AtanArgument_exact : q11EdgeS001G031082F01U / q11EdgeS001G031082Y = q11EdgeS001G031082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G031082F01U = N3.frac (782093509640672957909) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (782093509640672957909 : Int) * 40120537804218841 * (25141843590000000000 : Int) = (782093509640672957909 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082F01U / q11EdgeS001G031082Y) = N3.frac (782093509640672957909) (25141843590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082F01AtanArgument = N3.frac (782093509640672957909) (25141843590000000000) := rfl
  have hInt10 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782093509640672957909 : Int) * 25141843590000000000 = (782093509640672957909 : Int) * 25141843590000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082F01U / q11EdgeS001G031082Y) = q11EdgeS001G031082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082F01LogK : Int := 4
def q11EdgeS001G031082F01LogDown : Rat := ((522808076565 : Rat) / 549755813888)
def q11EdgeS001G031082F01LogUp : Rat := ((1045616153131 : Rat) / 1099511627776)
def q11EdgeS001G031082F01LogY : Rat := ((-26947737323 : Rat) / 1072563890453)
theorem q11EdgeS001G031082F01LogK_exact : logRed q11EdgeS001G031082F01LogArgument = q11EdgeS001G031082F01LogK := by
  have hBridge1 : q11EdgeS001G031082F01LogArgument = N3.frac (612302370121169429043480064357867285652281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17645692066844467429312445713642189045879 : Int) * 612302370121169429043480064357867285652281 + (268491867729837150209432111364519003932702 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082F01LogArgument.num = (612302370121169429043480064357867285652281 : Int) ∧ q11EdgeS001G031082F01LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (-17645692066844467429312445713642189045879) (268491867729837150209432111364519003932702) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 612302370121169429043480064357867285652281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (612302370121169429043480064357867285652281 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 612302370121169429043480064357867285652281 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (643863021479901271857271287753312400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (612302370121169429043480064357867285652281 : Int) * 1 * (643863021479901271857271287753312400000000 : Int) = (612302370121169429043480064357867285652281 : Int) * 40241438842493829491079455484582025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082F01LogArgument / pow2z (4 : Int)) = N3.frac (612302370121169429043480064357867285652281) (643863021479901271857271287753312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (643863021479901271857271287753312400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643863021479901271857271287753312399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (612302370121169429043480064357867285652281 : Int) * 3 ≤ (4 : Int) * 643863021479901271857271287753312400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738544975556096800298644957939647743043157 rfl
  have hBridge42 : (q11EdgeS001G031082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (643863021479901271857271287753312400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643863021479901271857271287753312399999999 rfl
  have hInt45 : (2 : Int) * 643863021479901271857271287753312400000000 ≤ (612302370121169429043480064357867285652281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549181067403705743415897617566977056956843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G031082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 612302370121169429043480064357867285652281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G031082F01LogDown_exact : rdn (q11EdgeS001G031082F01LogArgument / pow2z q11EdgeS001G031082F01LogK) = q11EdgeS001G031082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogArgument = N3.frac (612302370121169429043480064357867285652281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (643863021479901271857271287753312400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612302370121169429043480064357867285652281 : Int) * 1 * (643863021479901271857271287753312400000000 : Int) = (612302370121169429043480064357867285652281 : Int) * 40241438842493829491079455484582025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F01LogArgument / pow2z q11EdgeS001G031082F01LogK) = N3.frac (612302370121169429043480064357867285652281) (643863021479901271857271287753312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (643863021479901271857271287753312400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045616153130 : Int) * 643863021479901271857271287753312400000000 ≤ (612302370121169429043480064357867285652281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556897792690961922504107336190440237357056 rfl
  have hInt18 : (612302370121169429043480064357867285652281 : Int) * 1099511627776 < ((1045616153130 : Int)+1) * 643863021479901271857271287753312400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86965228788939349353163951562872162642943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082F01LogArgument / pow2z q11EdgeS001G031082F01LogK)) = N3.frac (1045616153130) 1099511627776 := root129_rdn_cert (1045616153130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F01LogDown = N3.frac (522808076565) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045616153130 : Int) * 549755813888 = (522808076565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082F01LogArgument / pow2z q11EdgeS001G031082F01LogK)) = q11EdgeS001G031082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F01LogUp_exact : rup (q11EdgeS001G031082F01LogArgument / pow2z q11EdgeS001G031082F01LogK) = q11EdgeS001G031082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogArgument = N3.frac (612302370121169429043480064357867285652281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (643863021479901271857271287753312400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612302370121169429043480064357867285652281 : Int) * 1 * (643863021479901271857271287753312400000000 : Int) = (612302370121169429043480064357867285652281 : Int) * 40241438842493829491079455484582025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F01LogArgument / pow2z q11EdgeS001G031082F01LogK) = N3.frac (612302370121169429043480064357867285652281) (643863021479901271857271287753312400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (643863021479901271857271287753312400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045616153131 : Int)-1) * 643863021479901271857271287753312400000000 < (612302370121169429043480064357867285652281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556897792690961922504107336190440237357055 rfl
  have hInt18 : (612302370121169429043480064357867285652281 : Int) * 1099511627776 ≤ (1045616153131 : Int) * 643863021479901271857271287753312400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86965228788939349353163951562872162642944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082F01LogArgument / pow2z q11EdgeS001G031082F01LogK)) = N3.frac (1045616153131) 1099511627776 := root129_rup_cert (1045616153131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F01LogUp = N3.frac (1045616153131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045616153131 : Int) * 1099511627776 = (1045616153131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082F01LogArgument / pow2z q11EdgeS001G031082F01LogK)) = q11EdgeS001G031082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F01LogY_exact : logCoordinate q11EdgeS001G031082F01LogDown = q11EdgeS001G031082F01LogY := by
  have hBridge1 : q11EdgeS001G031082F01LogDown = N3.frac (522808076565) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522808076565 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-26947737323 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082F01LogDown - (1 : Rat)) = N3.frac (-26947737323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522808076565 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1072563890453 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082F01LogDown + (1 : Rat)) = N3.frac (1072563890453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26947737323 : Int) * 549755813888 * (1072563890453 : Int) = (-26947737323 : Int) * 549755813888 * (1072563890453 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082F01LogDown - (1 : Rat)) / (q11EdgeS001G031082F01LogDown + (1 : Rat))) = N3.frac (-26947737323) (1072563890453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082F01LogDown = ((q11EdgeS001G031082F01LogDown - (1 : Rat)) / (q11EdgeS001G031082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082F01LogDown = N3.frac (-26947737323) (1072563890453) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt23 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26947737323 : Int) * 1072563890453 = (-26947737323 : Int) * 1072563890453 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082F01LogDown = q11EdgeS001G031082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082F01LogH0 : Rat := ((6982747898328764986003949530160494387914360441228839118337696022891070653644424111336463126101113264089821517033224181884812 : Rat) / 6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785)
def q11EdgeS001G031082F01LogH1 : Rat := ((2023633631315530377575733684075312833326452920645250141606646314892411828460632180291614781001109763 : Rat) / 6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865)
def q11EdgeS001G031082F01LogH2 : Rat := ((1055524055820565776714374650817070742450573938606540607288449236754661152352 : Rat) / 5275240559525841372855350856266117950340858361215685381423440373671465399985)
def q11EdgeS001G031082F01LogH3 : Rat := ((131081428021042782994557002495805725188709152795199 : Rat) / 917119486637487729288154188847495908225391443600933)
def q11EdgeS001G031082F01LogH4 : Rat := ((12660861915061889494854260 : Rat) / 113888936611263823469975691)
def q11EdgeS001G031082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F01LogP1 : Rat := ((726180546829407206329 : Rat) / 1150393299103674984545209)
def q11EdgeS001G031082F01LogP2 : Rat := ((527338186593456872584572065178476377656241 : Rat) / 1323404742622637416000222494729431325000564853681)
def q11EdgeS001G031082F01LogP3 : Rat := ((382942732704464483893996959428768789740165482860168404521549289 : Rat) / 1522435947915105735311789568907970548438920161967008768087572979414564329)
def q11EdgeS001G031082F01LogP4 : Rat := ((278085563039675537668153788492844001334708046044207784588615140396623161668366250081 : Rat) / 1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761)
def q11EdgeS001G031082F01LogP5 : Rat := ((201940326233515171567867790023646414767050308182002096884375606284723968231895803956528094479271979962649 : Rat) / 2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049)
def q11EdgeS001G031082F01LogP6 : Rat := ((146645136531162932614944597154727260933214805326710557517673626695811849248053270972384176304298743896032251324943172856405521 : Rat) / 2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241)
theorem q11EdgeS001G031082F01LogH6_exact : hsum (q11EdgeS001G031082F01LogY ^ 2) 6 0 = q11EdgeS001G031082F01LogH6 := by
  have hBridge1 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt2 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge6 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge8 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082F01LogH5_exact : hsum (q11EdgeS001G031082F01LogY ^ 2) 5 1 = q11EdgeS001G031082F01LogH5 := by
  have hBridge1 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt2 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge6 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge8 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (726180546829407206329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1150393299103674984545209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH6)) = q11EdgeS001G031082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 5 0 q11EdgeS001G031082F01LogH6 q11EdgeS001G031082F01LogH5 q11EdgeS001G031082F01LogH6_exact hBridge32
theorem q11EdgeS001G031082F01LogH4_exact : hsum (q11EdgeS001G031082F01LogY ^ 2) 4 2 = q11EdgeS001G031082F01LogH4 := by
  have hBridge1 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt2 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge6 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge8 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogH4 = N3.frac (12660861915061889494854260) (113888936611263823469975691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12654326290140424829997299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (726180546829407206329 : Int) * (1 : Int) * (12654326290140424829997299 : Int) = (726180546829407206329 : Int) * 1150393299103674984545209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH5) = N3.frac (726180546829407206329) (12654326290140424829997299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12654326290140424829997299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113888936611263823469975691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12654326290140424829997299 + (726180546829407206329 : Int) * 9) * (113888936611263823469975691 : Int) = (12660861915061889494854260 : Int) * 9 * 12654326290140424829997299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH5)) = N3.frac (12660861915061889494854260) (113888936611263823469975691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113888936611263823469975691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113888936611263823469975691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12660861915061889494854260 : Int) * 113888936611263823469975691 = (12660861915061889494854260 : Int) * 113888936611263823469975691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH5)) = q11EdgeS001G031082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 4 1 q11EdgeS001G031082F01LogH5 q11EdgeS001G031082F01LogH4 q11EdgeS001G031082F01LogH5_exact hBridge32
theorem q11EdgeS001G031082F01LogH3_exact : hsum (q11EdgeS001G031082F01LogY ^ 2) 3 3 = q11EdgeS001G031082F01LogH3 := by
  have hBridge1 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt2 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge6 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge8 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogH3 = N3.frac (131081428021042782994557002495805725188709152795199) (917119486637487729288154188847495908225391443600933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F01LogH4 = N3.frac (12660861915061889494854260) (113888936611263823469975691) := rfl
  have hInt19 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113888936611263823469975691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131017069519641104184022026978213701175055920514419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (726180546829407206329 : Int) * (12660861915061889494854260 : Int) * (131017069519641104184022026978213701175055920514419 : Int) = (9194071628811258647853645370289144807604611540 : Int) * 1150393299103674984545209 * 113888936611263823469975691 := rfl
  have hBridge23 : ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH4) = N3.frac (9194071628811258647853645370289144807604611540) (131017069519641104184022026978213701175055920514419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131017069519641104184022026978213701175055920514419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (917119486637487729288154188847495908225391443600933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131017069519641104184022026978213701175055920514419 + (9194071628811258647853645370289144807604611540 : Int) * 7) * (917119486637487729288154188847495908225391443600933 : Int) = (131081428021042782994557002495805725188709152795199 : Int) * 7 * 131017069519641104184022026978213701175055920514419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH4)) = N3.frac (131081428021042782994557002495805725188709152795199) (917119486637487729288154188847495908225391443600933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917119486637487729288154188847495908225391443600933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (917119486637487729288154188847495908225391443600933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131081428021042782994557002495805725188709152795199 : Int) * 917119486637487729288154188847495908225391443600933 = (131081428021042782994557002495805725188709152795199 : Int) * 917119486637487729288154188847495908225391443600933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH4)) = q11EdgeS001G031082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 3 2 q11EdgeS001G031082F01LogH4 q11EdgeS001G031082F01LogH3 q11EdgeS001G031082F01LogH4_exact hBridge32
theorem q11EdgeS001G031082F01LogH2_exact : hsum (q11EdgeS001G031082F01LogY ^ 2) 2 4 = q11EdgeS001G031082F01LogH2 := by
  have hBridge1 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt2 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge6 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge8 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogH2 = N3.frac (1055524055820565776714374650817070742450573938606540607288449236754661152352) (5275240559525841372855350856266117950340858361215685381423440373671465399985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F01LogH3 = N3.frac (131081428021042782994557002495805725188709152795199) (917119486637487729288154188847495908225391443600933) := rfl
  have hInt19 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (917119486637487729288154188847495908225391443600933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1055048111905168274571070171253223590068171672243137076284688074734293079997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (726180546829407206329 : Int) * (131081428021042782994557002495805725188709152795199 : Int) * (1055048111905168274571070171253223590068171672243137076284688074734293079997 : Int) = (95188783079500428660895912769430476480453272680706200752232404073614471 : Int) * 1150393299103674984545209 * 917119486637487729288154188847495908225391443600933 := rfl
  have hBridge23 : ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH3) = N3.frac (95188783079500428660895912769430476480453272680706200752232404073614471) (1055048111905168274571070171253223590068171672243137076284688074734293079997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1055048111905168274571070171253223590068171672243137076284688074734293079997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5275240559525841372855350856266117950340858361215685381423440373671465399985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1055048111905168274571070171253223590068171672243137076284688074734293079997 + (95188783079500428660895912769430476480453272680706200752232404073614471 : Int) * 5) * (5275240559525841372855350856266117950340858361215685381423440373671465399985 : Int) = (1055524055820565776714374650817070742450573938606540607288449236754661152352 : Int) * 5 * 1055048111905168274571070171253223590068171672243137076284688074734293079997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH3)) = N3.frac (1055524055820565776714374650817070742450573938606540607288449236754661152352) (5275240559525841372855350856266117950340858361215685381423440373671465399985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5275240559525841372855350856266117950340858361215685381423440373671465399985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5275240559525841372855350856266117950340858361215685381423440373671465399985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1055524055820565776714374650817070742450573938606540607288449236754661152352 : Int) * 5275240559525841372855350856266117950340858361215685381423440373671465399985 = (1055524055820565776714374650817070742450573938606540607288449236754661152352 : Int) * 5275240559525841372855350856266117950340858361215685381423440373671465399985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH3)) = q11EdgeS001G031082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 2 3 q11EdgeS001G031082F01LogH3 q11EdgeS001G031082F01LogH2 q11EdgeS001G031082F01LogH3_exact hBridge32
theorem q11EdgeS001G031082F01LogH1_exact : hsum (q11EdgeS001G031082F01LogY ^ 2) 1 5 = q11EdgeS001G031082F01LogH1 := by
  have hBridge1 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt2 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge6 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge8 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogH1 = N3.frac (2023633631315530377575733684075312833326452920645250141606646314892411828460632180291614781001109763) (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F01LogH2 = N3.frac (1055524055820565776714374650817070742450573938606540607288449236754661152352) (5275240559525841372855350856266117950340858361215685381423440373671465399985) := rfl
  have hInt19 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5275240559525841372855350856266117950340858361215685381423440373671465399985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (726180546829407206329 : Int) * (1055524055820565776714374650817070742450573938606540607288449236754661152352 : Int) * (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 : Int) = (766501036047372192114549582547755257583824682469760535154202850457990880987380356933296167635808 : Int) * 1150393299103674984545209 * 5275240559525841372855350856266117950340858361215685381423440373671465399985 := rfl
  have hBridge23 : ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH2) = N3.frac (766501036047372192114549582547755257583824682469760535154202850457990880987380356933296167635808) (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 + (766501036047372192114549582547755257583824682469760535154202850457990880987380356933296167635808 : Int) * 3) * (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 : Int) = (2023633631315530377575733684075312833326452920645250141606646314892411828460632180291614781001109763 : Int) * 3 * 6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH2)) = N3.frac (2023633631315530377575733684075312833326452920645250141606646314892411828460632180291614781001109763) (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2023633631315530377575733684075312833326452920645250141606646314892411828460632180291614781001109763 : Int) * 6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 = (2023633631315530377575733684075312833326452920645250141606646314892411828460632180291614781001109763 : Int) * 6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH2)) = q11EdgeS001G031082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 1 4 q11EdgeS001G031082F01LogH2 q11EdgeS001G031082F01LogH1 q11EdgeS001G031082F01LogH2_exact hBridge32
theorem q11EdgeS001G031082F01LogH0_exact : hsum (q11EdgeS001G031082F01LogY ^ 2) 0 6 = q11EdgeS001G031082F01LogH0 := by
  have hBridge1 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt2 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge6 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge8 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F01LogH0 = N3.frac (6982747898328764986003949530160494387914360441228839118337696022891070653644424111336463126101113264089821517033224181884812) (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F01LogH1 = N3.frac (2023633631315530377575733684075312833326452920645250141606646314892411828460632180291614781001109763) (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865) := rfl
  have hInt19 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (726180546829407206329 : Int) * (2023633631315530377575733684075312833326452920645250141606646314892411828460632180291614781001109763 : Int) * (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 : Int) = (1469523376971090864650356062628426000957218870883477345105811386190819720502098339033822970101960782355644192378517290027 : Int) * 1150393299103674984545209 * 6068601390838449016150857403478295234206607287888341143214476336125861512738934399804044454500421865 := rfl
  have hBridge23 : ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH1) = N3.frac (1469523376971090864650356062628426000957218870883477345105811386190819720502098339033822970101960782355644192378517290027) (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 + (1469523376971090864650356062628426000957218870883477345105811386190819720502098339033822970101960782355644192378517290027 : Int) * 1) * (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 : Int) = (6982747898328764986003949530160494387914360441228839118337696022891070653644424111336463126101113264089821517033224181884812 : Int) * 1 * 6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH1)) = N3.frac (6982747898328764986003949530160494387914360441228839118337696022891070653644424111336463126101113264089821517033224181884812) (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6982747898328764986003949530160494387914360441228839118337696022891070653644424111336463126101113264089821517033224181884812 : Int) * 6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 = (6982747898328764986003949530160494387914360441228839118337696022891070653644424111336463126101113264089821517033224181884812 : Int) * 6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F01LogY ^ 2) * q11EdgeS001G031082F01LogH1)) = q11EdgeS001G031082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 0 5 q11EdgeS001G031082F01LogH1 q11EdgeS001G031082F01LogH0 q11EdgeS001G031082F01LogH1_exact hBridge32
theorem q11EdgeS001G031082F01LogP0_exact : (q11EdgeS001G031082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F01LogP0 := by
  have hBridge1 : q11EdgeS001G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082F01LogP1_exact : (q11EdgeS001G031082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F01LogP1 := by
  have hBridge1 : q11EdgeS001G031082F01LogP1 = N3.frac (726180546829407206329) (1150393299103674984545209) := rfl
  have hBridge2 : q11EdgeS001G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt4 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge8 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge10 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (726180546829407206329 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1 * 1150393299103674984545209 := rfl
  have hBridge15 : (q11EdgeS001G031082F01LogP0 * (q11EdgeS001G031082F01LogY ^ 2)) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (726180546829407206329 : Int) * 1150393299103674984545209 = (726180546829407206329 : Int) * 1150393299103674984545209 := rfl
  have hBridge19 : (q11EdgeS001G031082F01LogP0 * (q11EdgeS001G031082F01LogY ^ 2)) = q11EdgeS001G031082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 0 q11EdgeS001G031082F01LogP0 q11EdgeS001G031082F01LogP1 q11EdgeS001G031082F01LogP0_exact hBridge19
theorem q11EdgeS001G031082F01LogP2_exact : (q11EdgeS001G031082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F01LogP2 := by
  have hBridge1 : q11EdgeS001G031082F01LogP2 = N3.frac (527338186593456872584572065178476377656241) (1323404742622637416000222494729431325000564853681) := rfl
  have hBridge2 : q11EdgeS001G031082F01LogP1 = N3.frac (726180546829407206329) (1150393299103674984545209) := rfl
  have hBridge3 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt4 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge8 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge10 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge9.trans hBridge8
  have hInt11 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1323404742622637416000222494729431325000564853681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (726180546829407206329 : Int) * (726180546829407206329 : Int) * (1323404742622637416000222494729431325000564853681 : Int) = (527338186593456872584572065178476377656241 : Int) * 1150393299103674984545209 * 1150393299103674984545209 := rfl
  have hBridge15 : (q11EdgeS001G031082F01LogP1 * (q11EdgeS001G031082F01LogY ^ 2)) = N3.frac (527338186593456872584572065178476377656241) (1323404742622637416000222494729431325000564853681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1323404742622637416000222494729431325000564853681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1323404742622637416000222494729431325000564853681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527338186593456872584572065178476377656241 : Int) * 1323404742622637416000222494729431325000564853681 = (527338186593456872584572065178476377656241 : Int) * 1323404742622637416000222494729431325000564853681 := rfl
  have hBridge19 : (q11EdgeS001G031082F01LogP1 * (q11EdgeS001G031082F01LogY ^ 2)) = q11EdgeS001G031082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 1 q11EdgeS001G031082F01LogP1 q11EdgeS001G031082F01LogP2 q11EdgeS001G031082F01LogP1_exact hBridge19
theorem q11EdgeS001G031082F01LogP3_exact : (q11EdgeS001G031082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F01LogP3 := by
  have hBridge1 : q11EdgeS001G031082F01LogP3 = N3.frac (382942732704464483893996959428768789740165482860168404521549289) (1522435947915105735311789568907970548438920161967008768087572979414564329) := rfl
  have hBridge2 : q11EdgeS001G031082F01LogP2 = N3.frac (527338186593456872584572065178476377656241) (1323404742622637416000222494729431325000564853681) := rfl
  have hBridge3 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt4 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge8 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge10 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge9.trans hBridge8
  have hInt11 : (1323404742622637416000222494729431325000564853681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1522435947915105735311789568907970548438920161967008768087572979414564329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (527338186593456872584572065178476377656241 : Int) * (726180546829407206329 : Int) * (1522435947915105735311789568907970548438920161967008768087572979414564329 : Int) = (382942732704464483893996959428768789740165482860168404521549289 : Int) * 1323404742622637416000222494729431325000564853681 * 1150393299103674984545209 := rfl
  have hBridge15 : (q11EdgeS001G031082F01LogP2 * (q11EdgeS001G031082F01LogY ^ 2)) = N3.frac (382942732704464483893996959428768789740165482860168404521549289) (1522435947915105735311789568907970548438920161967008768087572979414564329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1522435947915105735311789568907970548438920161967008768087572979414564329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1522435947915105735311789568907970548438920161967008768087572979414564329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (382942732704464483893996959428768789740165482860168404521549289 : Int) * 1522435947915105735311789568907970548438920161967008768087572979414564329 = (382942732704464483893996959428768789740165482860168404521549289 : Int) * 1522435947915105735311789568907970548438920161967008768087572979414564329 := rfl
  have hBridge19 : (q11EdgeS001G031082F01LogP2 * (q11EdgeS001G031082F01LogY ^ 2)) = q11EdgeS001G031082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 2 q11EdgeS001G031082F01LogP2 q11EdgeS001G031082F01LogP3 q11EdgeS001G031082F01LogP2_exact hBridge19
theorem q11EdgeS001G031082F01LogP4_exact : (q11EdgeS001G031082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F01LogP4 := by
  have hBridge1 : q11EdgeS001G031082F01LogP4 = N3.frac (278085563039675537668153788492844001334708046044207784588615140396623161668366250081) (1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761) := rfl
  have hBridge2 : q11EdgeS001G031082F01LogP3 = N3.frac (382942732704464483893996959428768789740165482860168404521549289) (1522435947915105735311789568907970548438920161967008768087572979414564329) := rfl
  have hBridge3 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt4 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge8 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge10 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge9.trans hBridge8
  have hInt11 : (1522435947915105735311789568907970548438920161967008768087572979414564329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382942732704464483893996959428768789740165482860168404521549289 : Int) * (726180546829407206329 : Int) * (1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761 : Int) = (278085563039675537668153788492844001334708046044207784588615140396623161668366250081 : Int) * 1522435947915105735311789568907970548438920161967008768087572979414564329 * 1150393299103674984545209 := rfl
  have hBridge15 : (q11EdgeS001G031082F01LogP3 * (q11EdgeS001G031082F01LogY ^ 2)) = N3.frac (278085563039675537668153788492844001334708046044207784588615140396623161668366250081) (1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278085563039675537668153788492844001334708046044207784588615140396623161668366250081 : Int) * 1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761 = (278085563039675537668153788492844001334708046044207784588615140396623161668366250081 : Int) * 1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761 := rfl
  have hBridge19 : (q11EdgeS001G031082F01LogP3 * (q11EdgeS001G031082F01LogY ^ 2)) = q11EdgeS001G031082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 3 q11EdgeS001G031082F01LogP3 q11EdgeS001G031082F01LogP4 q11EdgeS001G031082F01LogP3_exact hBridge19
theorem q11EdgeS001G031082F01LogP5_exact : (q11EdgeS001G031082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F01LogP5 := by
  have hBridge1 : q11EdgeS001G031082F01LogP5 = N3.frac (201940326233515171567867790023646414767050308182002096884375606284723968231895803956528094479271979962649) (2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049) := rfl
  have hBridge2 : q11EdgeS001G031082F01LogP4 = N3.frac (278085563039675537668153788492844001334708046044207784588615140396623161668366250081) (1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761) := rfl
  have hBridge3 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt4 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge8 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge10 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge9.trans hBridge8
  have hInt11 : (1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278085563039675537668153788492844001334708046044207784588615140396623161668366250081 : Int) * (726180546829407206329 : Int) * (2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049 : Int) = (201940326233515171567867790023646414767050308182002096884375606284723968231895803956528094479271979962649 : Int) * 1751400112796089182150319596963432968024994888279463533395231265837189469765926233709680939249761 * 1150393299103674984545209 := rfl
  have hBridge15 : (q11EdgeS001G031082F01LogP4 * (q11EdgeS001G031082F01LogY ^ 2)) = N3.frac (201940326233515171567867790023646414767050308182002096884375606284723968231895803956528094479271979962649) (2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201940326233515171567867790023646414767050308182002096884375606284723968231895803956528094479271979962649 : Int) * 2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049 = (201940326233515171567867790023646414767050308182002096884375606284723968231895803956528094479271979962649 : Int) * 2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049 := rfl
  have hBridge19 : (q11EdgeS001G031082F01LogP4 * (q11EdgeS001G031082F01LogY ^ 2)) = q11EdgeS001G031082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 4 q11EdgeS001G031082F01LogP4 q11EdgeS001G031082F01LogP5 q11EdgeS001G031082F01LogP4_exact hBridge19
theorem q11EdgeS001G031082F01LogP6_exact : (q11EdgeS001G031082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F01LogP6 := by
  have hBridge1 : q11EdgeS001G031082F01LogP6 = N3.frac (146645136531162932614944597154727260933214805326710557517673626695811849248053270972384176304298743896032251324943172856405521) (2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241) := rfl
  have hBridge2 : q11EdgeS001G031082F01LogP5 = N3.frac (201940326233515171567867790023646414767050308182002096884375606284723968231895803956528094479271979962649) (2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049) := rfl
  have hBridge3 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hInt4 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge8 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge10 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge9.trans hBridge8
  have hInt11 : (2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201940326233515171567867790023646414767050308182002096884375606284723968231895803956528094479271979962649 : Int) * (726180546829407206329 : Int) * (2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241 : Int) = (146645136531162932614944597154727260933214805326710557517673626695811849248053270972384176304298743896032251324943172856405521 : Int) * 2014798953810041528178729920374564491172699342671848669839131374171682491752935645886703983587593449727984378886246945049 * 1150393299103674984545209 := rfl
  have hBridge15 : (q11EdgeS001G031082F01LogP5 * (q11EdgeS001G031082F01LogY ^ 2)) = N3.frac (146645136531162932614944597154727260933214805326710557517673626695811849248053270972384176304298743896032251324943172856405521) (2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146645136531162932614944597154727260933214805326710557517673626695811849248053270972384176304298743896032251324943172856405521 : Int) * 2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241 = (146645136531162932614944597154727260933214805326710557517673626695811849248053270972384176304298743896032251324943172856405521 : Int) * 2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241 := rfl
  have hBridge19 : (q11EdgeS001G031082F01LogP5 * (q11EdgeS001G031082F01LogY ^ 2)) = q11EdgeS001G031082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01LogY ^ 2) 5 q11EdgeS001G031082F01LogP5 q11EdgeS001G031082F01LogP6 q11EdgeS001G031082F01LogP5_exact hBridge19
def q11EdgeS001G031082F01LogPositive : QI := ⟨((748308083143 : Rat) / 274877906944), ((1496616166287 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082F01LogPositive_exact : logPos q11EdgeS001G031082F01LogArgument q11EdgeS001G031082F01LogK = q11EdgeS001G031082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082F01LogArgument q11EdgeS001G031082F01LogK q11EdgeS001G031082F01LogDown q11EdgeS001G031082F01LogUp q11EdgeS001G031082F01LogY q11EdgeS001G031082F01LogH0 q11EdgeS001G031082F01LogP6 q11EdgeS001G031082F01LogPositive
    q11EdgeS001G031082F01LogDown_exact q11EdgeS001G031082F01LogUp_exact q11EdgeS001G031082F01LogY_exact q11EdgeS001G031082F01LogH0_exact q11EdgeS001G031082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F01LogDown = N3.frac (522808076565) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082F01LogUp = N3.frac (1045616153131) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082F01LogY = N3.frac (-26947737323) (1072563890453) := rfl
  have hBridge7 : q11EdgeS001G031082F01LogH0 = N3.frac (6982747898328764986003949530160494387914360441228839118337696022891070653644424111336463126101113264089821517033224181884812) (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785) := rfl
  have hBridge8 : q11EdgeS001G031082F01LogP6 = N3.frac (146645136531162932614944597154727260933214805326710557517673626695811849248053270972384176304298743896032251324943172856405521) (2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522808076565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522808076564 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1072563890453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072563890452 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26947737323 : Int) * 1 < (0 : Int) * 1072563890453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26947737322 rfl
  have hBridge16 : q11EdgeS001G031082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082F01LogY) = N3.frac (26947737323) (1072563890453) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26947737323) (1072563890453))
  have hInt18 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26947737323 : Int) * (6982747898328764986003949530160494387914360441228839118337696022891070653644424111336463126101113264089821517033224181884812 : Int) * (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 : Int) = (-188169256156893869537834203379314268797331850989777135893191144833890367016643853595902714794048225378563638918964695517203488819238276 : Int) * 1072563890453 * 6981278374951793895139299174097865961913403222357955640992590211504879833923922012997429303131011303307465872840845664594785 := rfl
  have hBridge22 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0) = N3.frac (-188169256156893869537834203379314268797331850989777135893191144833890367016643853595902714794048225378563638918964695517203488819238276) (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-188169256156893869537834203379314268797331850989777135893191144833890367016643853595902714794048225378563638918964695517203488819238276 : Int) * (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 : Int) = (-376338512313787739075668406758628537594663701979554271786382289667780734033287707191805429588096450757127277837929391034406977638476552 : Int) * 1 * 7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) = N3.frac (-376338512313787739075668406758628537594663701979554271786382289667780734033287707191805429588096450757127277837929391034406977638476552) (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2486000614636745659541500982747669403888992433937424844112326443855573650197877894296601655137405374700409593217127568020040772447608832802801523343984259173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26947737323 : Int) * (146645136531162932614944597154727260933214805326710557517673626695811849248053270972384176304298743896032251324943172856405521 : Int) * (2486000614636745659541500982747669403888992433937424844112326443855573650197877894296601655137405374700409593217127568020040772447608832802801523343984259173 : Int) = (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283 : Int) * 1072563890453 * 2317811215504166543326489892010786865860369384338193142981090804842534383293670103572635750602233475972790607934277390809617051727195764879220241 := rfl
  have hBridge32 : ((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) = N3.frac (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283) (2486000614636745659541500982747669403888992433937424844112326443855573650197877894296601655137405374700409593217127568020040772447608832802801523343984259173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1072563890453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26947737323 : Int) * (-26947737323 : Int) * (1150393299103674984545209 : Int) = (726180546829407206329 : Int) * 1072563890453 * 1072563890453 := rfl
  have hBridge37 : (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) = N3.frac (726180546829407206329) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082F01LogY ^ 2) = (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogY) := pow_two q11EdgeS001G031082F01LogY
  have hBridge39 : (q11EdgeS001G031082F01LogY ^ 2) = N3.frac (726180546829407206329) (1150393299103674984545209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1150393299103674984545209 - (726180546829407206329 : Int) * 1) * (1150393299103674984545209 : Int) = (1149667118556845577338880 : Int) * 1 * 1150393299103674984545209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2)) = N3.frac (1149667118556845577338880) (1150393299103674984545209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2486000614636745659541500982747669403888992433937424844112326443855573650197877894296601655137405374700409593217127568020040772447608832802801523343984259173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1150393299103674984545209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2484431338036158941718387140591251778765367163233015394012168842843833166949385304908580359737043415080385894951882925691682488196328832768362162639192719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1149667118556845577338880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283 : Int) * 1150393299103674984545209 * (2484431338036158941718387140591251778765367163233015394012168842843833166949385304908580359737043415080385894951882925691682488196328832768362162639192719360 : Int) = (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283 : Int) * 2486000614636745659541500982747669403888992433937424844112326443855573650197877894296601655137405374700409593217127568020040772447608832802801523343984259173 * (1149667118556845577338880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))) = N3.frac (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283) (2484431338036158941718387140591251778765367163233015394012168842843833166949385304908580359737043415080385894951882925691682488196328832768362162639192719360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2484431338036158941718387140591251778765367163233015394012168842843833166949385304908580359737043415080385894951882925691682488196328832768362162639192719360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283 : Int) * (1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680 : Int) = (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283 : Int) * 1 * 2484431338036158941718387140591251778765367163233015394012168842843833166949385304908580359737043415080385894951882925691682488196328832768362162639192719360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2)))) = N3.frac (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283) (1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G031082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G031082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G031082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1045616153131 : Int) * 549755813888 - (522808076565 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G031082F01LogUp - q11EdgeS001G031082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045616153130 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522808076565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1045616153130 : Int) = (1 : Int) * 1099511627776 * (522808076565 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082F01LogUp - q11EdgeS001G031082F01LogDown) / q11EdgeS001G031082F01LogDown) = N3.frac (1) (1045616153130) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19130121302878423851231580982552638696493327156894218533893700089897515385510266847796068769975234296118971391129498527825955159111732012316388652321783939072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-376338512313787739075668406758628537594663701979554271786382289667780734033287707191805429588096450757127277837929391034406977638476552 : Int) * 1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680 - (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283 : Int) * 7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605) * (19130121302878423851231580982552638696493327156894218533893700089897515385510266847796068769975234296118971391129498527825955159111732012316388652321783939072 : Int) = (-961475584563916217418825942900203878586842204588130318905232873068650664653479084433434287141012087234899809831466115603702118252421389032298179236024250451 : Int) * 7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 * 1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) = N3.frac (-961475584563916217418825942900203878586842204588130318905232873068650664653479084433434287141012087234899809831466115603702118252421389032298179236024250451) (19130121302878423851231580982552638696493327156894218533893700089897515385510266847796068769975234296118971391129498527825955159111732012316388652321783939072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19130121302878423851231580982552638696493327156894218533893700089897515385510266847796068769975234296118971391129498527825955159111732012316388652321783939072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9121952678145610738387861720348662708517707422682866351076936764668233578448422836206468949306122921046720214428662551796891765170923238905138326798336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-961475584563916217418825942900203878586842204588130318905232873068650664653479084433434287141012087234899809831466115603702118252421389032298179236024250451 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 19130121302878423851231580982552638696493327156894218533893700089897515385510266847796068769975234296118971391129498527825955159111732012316388652321783939072) * (9121952678145610738387861720348662708517707422682866351076936764668233578448422836206468949306122921046720214428662551796891765170923238905138326798336000000000000000000000 : Int) = (24832955834806343103592311125534210461013880176295044294526646653195515844219874427505569686371910614596210821479091698313836673853289504789622813879248096749587173792061073 : Int) * 19130121302878423851231580982552638696493327156894218533893700089897515385510266847796068769975234296118971391129498527825955159111732012316388652321783939072 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) + ((q11EdgeS001G031082F01LogK : Rat) * L2.lo)) = N3.frac (24832955834806343103592311125534210461013880176295044294526646653195515844219874427505569686371910614596210821479091698313836673853289504789622813879248096749587173792061073) (9121952678145610738387861720348662708517707422682866351076936764668233578448422836206468949306122921046720214428662551796891765170923238905138326798336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (95650606514392119256157904912763193482466635784471092669468500449487576927551334238980343849876171480594856955647492639129775795558660061581943261608919695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-376338512313787739075668406758628537594663701979554271786382289667780734033287707191805429588096450757127277837929391034406977638476552 : Int) * 1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680 + (3951754618937250111821876508323643415335552419878777299637151822243498137767414615274749570089963466229126730640887340036599577874960283 : Int) * 7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605) * (95650606514392119256157904912763193482466635784471092669468500449487576927551334238980343849876171480594856955647492639129775795558660061581943261608919695360 : Int) = (-4807377922819581086485559503184682875713642040658810508564489292681921619123274041541672722488878585422187615363476204219225074743410294795854561187377368673 : Int) * 7487867094173693726502021448542296882674764884057555534478609923797240034467706323084690005254022137427773583014704817304320959375087605 * 1242215669018079470859193570295625889382683581616507697006084421421916583474692652454290179868521707540192947475941462845841244098164416384181081319596359680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) = N3.frac (-4807377922819581086485559503184682875713642040658810508564489292681921619123274041541672722488878585422187615363476204219225074743410294795854561187377368673) (95650606514392119256157904912763193482466635784471092669468500449487576927551334238980343849876171480594856955647492639129775795558660061581943261608919695360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (95650606514392119256157904912763193482466635784471092669468500449487576927551334238980343849876171480594856955647492639129775795558660061581943261608919695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045616153130 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (31883535504797373085385968304254397827488878594823697556489500149829192309183778079660114616625390493531618985215830879709925265186220020527314420536306565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4807377922819581086485559503184682875713642040658810508564489292681921619123274041541672722488878585422187615363476204219225074743410294795854561187377368673 : Int) * 1045616153130 + (1 : Int) * 95650606514392119256157904912763193482466635784471092669468500449487576927551334238980343849876171480594856955647492639129775795558660061581943261608919695360) * (31883535504797373085385968304254397827488878594823697556489500149829192309183778079660114616625390493531618985215830879709925265186220020527314420536306565120 : Int) = (-1602459307576034447579315148932284229114024360709027276075317887199951302341950418627691714440737397832650657444512993606808099140327792226763162839065969867 : Int) * 95650606514392119256157904912763193482466635784471092669468500449487576927551334238980343849876171480594856955647492639129775795558660061581943261608919695360 * 1045616153130 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) + ((q11EdgeS001G031082F01LogUp - q11EdgeS001G031082F01LogDown) / q11EdgeS001G031082F01LogDown)) = N3.frac (-1602459307576034447579315148932284229114024360709027276075317887199951302341950418627691714440737397832650657444512993606808099140327792226763162839065969867) (31883535504797373085385968304254397827488878594823697556489500149829192309183778079660114616625390493531618985215830879709925265186220020527314420536306565120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31883535504797373085385968304254397827488878594823697556489500149829192309183778079660114616625390493531618985215830879709925265186220020527314420536306565120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3040650892715203579462620573449554236172569140894288783692312254889411192816140945402156316435374307015573404809554183932297255056974412968379442266112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1602459307576034447579315148932284229114024360709027276075317887199951302341950418627691714440737397832650657444512993606808099140327792226763162839065969867 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 31883535504797373085385968304254397827488878594823697556489500149829192309183778079660114616625390493531618985215830879709925265186220020527314420536306565120) * (3040650892715203579462620573449554236172569140894288783692312254889411192816140945402156316435374307015573404809554183932297255056974412968379442266112000000000000000000000 : Int) = (8277651944938355700386775302932845365724489649386474170748577361332343292414551056068510977257543532871908570469407935130811111541989087956128305680199384876037565120324389 : Int) * 31883535504797373085385968304254397827488878594823697556489500149829192309183778079660114616625390493531618985215830879709925265186220020527314420536306565120 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) + ((q11EdgeS001G031082F01LogUp - q11EdgeS001G031082F01LogDown) / q11EdgeS001G031082F01LogDown)) + ((q11EdgeS001G031082F01LogK : Rat) * L2.hi)) = N3.frac (8277651944938355700386775302932845365724489649386474170748577361332343292414551056068510977257543532871908570469407935130811111541989087956128305680199384876037565120324389) (3040650892715203579462620573449554236172569140894288783692312254889411192816140945402156316435374307015573404809554183932297255056974412968379442266112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9121952678145610738387861720348662708517707422682866351076936764668233578448422836206468949306122921046720214428662551796891765170923238905138326798336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993232332572 : Int) * 9121952678145610738387861720348662708517707422682866351076936764668233578448422836206468949306122921046720214428662551796891765170923238905138326798336000000000000000000000 ≤ (24832955834806343103592311125534210461013880176295044294526646653195515844219874427505569686371910614596210821479091698313836673853289504789622813879248096749587173792061073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250465632503198663337985427010058605107610864065132721344348132085738024124084241724911731423806061572636953738767530254926964626715162537078035888336112120476920235163648 rfl
  have hInt115 : (24832955834806343103592311125534210461013880176295044294526646653195515844219874427505569686371910614596210821479091698313836673853289504789622813879248096749587173792061073 : Int) * 1099511627776 < ((2993232332572 : Int)+1) * 9121952678145610738387861720348662708517707422682866351076936764668233578448422836206468949306122921046720214428662551796891765170923238905138326798336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8871487045642412075049876293338604103410096558617733629732588632582495554324338594481557217882316859474083260689895021541964800544208076368060290909999887879523079764836351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) + ((q11EdgeS001G031082F01LogK : Rat) * L2.lo))) = N3.frac (2993232332572) 1099511627776 := root129_rdn_cert (2993232332572 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3040650892715203579462620573449554236172569140894288783692312254889411192816140945402156316435374307015573404809554183932297255056974412968379442266112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993232332574 : Int)-1) * 3040650892715203579462620573449554236172569140894288783692312254889411192816140945402156316435374307015573404809554183932297255056974412968379442266112000000000000000000000 < (8277651944938355700386775302932845365724489649386474170748577361332343292414551056068510977257543532871908570469407935130811111541989087956128305680199384876037565120324389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240216573693129181580215597139190586655035971937204764282104727566362315718556993145272604595735705458476358747550478127681330152491387209725805619803202371470250542628863 rfl
  have hInt119 : (8277651944938355700386775302932845365724489649386474170748577361332343292414551056068510977257543532871908570469407935130811111541989087956128305680199384876037565120324389 : Int) * 1099511627776 ≤ (2993232332574 : Int) * 3040650892715203579462620573449554236172569140894288783692312254889411192816140945402156316435374307015573404809554183932297255056974412968379442266112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2800434319022074397882404976310363649517533168957084019410207527323048877097583952256883711839638601557097046062003705804615924904483025758653636646308797628529749457371136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) + ((q11EdgeS001G031082F01LogUp - q11EdgeS001G031082F01LogDown) / q11EdgeS001G031082F01LogDown)) + ((q11EdgeS001G031082F01LogK : Rat) * L2.hi))) = N3.frac (2993232332574) 1099511627776 := root129_rup_cert (2993232332574 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082F01LogPositive.lo = N3.frac (748308083143) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G031082F01LogPositive.hi = N3.frac (1496616166287) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993232332572 : Int) * 274877906944 = (748308083143 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) + ((q11EdgeS001G031082F01LogK : Rat) * L2.lo))) = q11EdgeS001G031082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993232332574 : Int) * 549755813888 = (1496616166287 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082F01LogY * q11EdgeS001G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F01LogY) * q11EdgeS001G031082F01LogP6) / ((1 : Rat) - (q11EdgeS001G031082F01LogY ^ 2))))) + ((q11EdgeS001G031082F01LogUp - q11EdgeS001G031082F01LogDown) / q11EdgeS001G031082F01LogDown)) + ((q11EdgeS001G031082F01LogK : Rat) * L2.hi))) = q11EdgeS001G031082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082F01LogValue : QI := ⟨((748308083143 : Rat) / 274877906944), ((1496616166287 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082F01LogValue_exact : logI q11EdgeS001G031082F01LogArgument = q11EdgeS001G031082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082F01LogArgument q11EdgeS001G031082F01LogK q11EdgeS001G031082F01LogPositive q11EdgeS001G031082F01LogValue q11EdgeS001G031082F01LogK_exact q11EdgeS001G031082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F01LogArgument = N3.frac (612302370121169429043480064357867285652281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (612302370121169429043480064357867285652281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612302370121169429043480064357867285652280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F01LogPositive.lo = N3.frac (748308083143) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G031082F01LogPositive.hi = N3.frac (1496616166287) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G031082F01LogValue.lo = N3.frac (748308083143) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G031082F01LogValue.hi = N3.frac (1496616166287) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748308083143 : Int) * 274877906944 = (748308083143 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G031082F01LogPositive.lo = q11EdgeS001G031082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1496616166287 : Int) * 549755813888 = (1496616166287 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G031082F01LogPositive.hi = q11EdgeS001G031082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082F01AtanMagnitude : Rat := ((782093509640672957909 : Rat) / 25141843590000000000)
def q11EdgeS001G031082F01AtanReduced : Rat := ((25141843590000000000 : Rat) / 782093509640672957909)
def q11EdgeS001G031082F01AtanRatio : Rat := ((25141843590000000000 : Rat) / 782093509640672957909)
def q11EdgeS001G031082F01AtanDown : Rat := ((35345836565 : Rat) / 1099511627776)
def q11EdgeS001G031082F01AtanUp : Rat := ((17672918283 : Rat) / 549755813888)
def q11EdgeS001G031082F01AtanIndex : Nat := 0
theorem q11EdgeS001G031082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082F01AtanArgument = q11EdgeS001G031082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082F01AtanArgument = N3.frac (782093509640672957909) (25141843590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (0 : Int) * 25141843590000000000 ≤ (782093509640672957909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782093509640672957909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082F01AtanMagnitude = N3.frac (782093509640672957909) (25141843590000000000) := rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782093509640672957909 : Int) * 25141843590000000000 = (782093509640672957909 : Int) * 25141843590000000000 := rfl
  have hBridge11 : q11EdgeS001G031082F01AtanArgument = q11EdgeS001G031082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082F01AtanMagnitude = q11EdgeS001G031082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G031082F01AtanMagnitude = N3.frac (782093509640672957909) (25141843590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (1 : Int) * 25141843590000000000 < (782093509640672957909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756951666050672957908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25141843590000000000 * (782093509640672957909 : Int) = (25141843590000000000 : Int) * 1 * (782093509640672957909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082F01AtanMagnitude) = N3.frac (25141843590000000000) (782093509640672957909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082F01AtanReduced = N3.frac (25141843590000000000) (782093509640672957909) := rfl
  have hInt14 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25141843590000000000 : Int) * 782093509640672957909 = (25141843590000000000 : Int) * 782093509640672957909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082F01AtanMagnitude) = q11EdgeS001G031082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082F01AtanIndex_exact : atIdx q11EdgeS001G031082F01AtanReduced = q11EdgeS001G031082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G031082F01AtanReduced = N3.frac (25141843590000000000) (782093509640672957909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (782093509640672957909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782093509640672957908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25141843590000000000 : Int) * 8 < (1 : Int) * 782093509640672957909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580958760920672957908 rfl
  have hBridge13 : q11EdgeS001G031082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082F01AtanIndex]
theorem q11EdgeS001G031082F01AtanRatio_exact : (q11EdgeS001G031082F01AtanReduced - (q11EdgeS001G031082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082F01AtanReduced * ((q11EdgeS001G031082F01AtanIndex : Rat) / 4)) = q11EdgeS001G031082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G031082F01AtanReduced = N3.frac (25141843590000000000) (782093509640672957909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25141843590000000000 : Int) * 1 - (0 : Int) * 782093509640672957909) * (782093509640672957909 : Int) = (25141843590000000000 : Int) * 782093509640672957909 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082F01AtanReduced - ((q11EdgeS001G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (25141843590000000000) (782093509640672957909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25141843590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 782093509640672957909 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082F01AtanReduced * ((q11EdgeS001G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082F01AtanReduced * ((q11EdgeS001G031082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25141843590000000000 : Int) * 1 * (782093509640672957909 : Int) = (25141843590000000000 : Int) * 782093509640672957909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F01AtanReduced - ((q11EdgeS001G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F01AtanReduced * ((q11EdgeS001G031082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25141843590000000000) (782093509640672957909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082F01AtanRatio = N3.frac (25141843590000000000) (782093509640672957909) := rfl
  have hInt35 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (782093509640672957909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25141843590000000000 : Int) * 782093509640672957909 = (25141843590000000000 : Int) * 782093509640672957909 := rfl
  have hBridge38 : ((q11EdgeS001G031082F01AtanReduced - ((q11EdgeS001G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F01AtanReduced * ((q11EdgeS001G031082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082F01AtanDown_exact : rdn q11EdgeS001G031082F01AtanRatio = q11EdgeS001G031082F01AtanDown := by
  have hBridge1 : q11EdgeS001G031082F01AtanRatio = N3.frac (25141843590000000000) (782093509640672957909) := rfl
  have hInt2 : 0 < (782093509640672957909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35345836565 : Int) * 782093509640672957909 ≤ (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 624013308973361857415 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 < ((35345836565 : Int)+1) * 782093509640672957909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158080200667311100493 rfl
  have hBridge5 : (rdn q11EdgeS001G031082F01AtanRatio) = N3.frac (35345836565) 1099511627776 := root129_rdn_cert (35345836565 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35345836565 : Int) * 1099511627776 = (35345836565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082F01AtanRatio) = q11EdgeS001G031082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082F01AtanUp_exact : rup q11EdgeS001G031082F01AtanRatio = q11EdgeS001G031082F01AtanUp := by
  have hBridge1 : q11EdgeS001G031082F01AtanRatio = N3.frac (25141843590000000000) (782093509640672957909) := rfl
  have hInt2 : 0 < (782093509640672957909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35345836566 : Int)-1) * 782093509640672957909 < (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624013308973361857414 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 ≤ (35345836566 : Int) * 782093509640672957909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158080200667311100494 rfl
  have hBridge5 : (rup q11EdgeS001G031082F01AtanRatio) = N3.frac (35345836566) 1099511627776 := root129_rup_cert (35345836566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F01AtanUp = N3.frac (17672918283) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35345836566 : Int) * 549755813888 = (17672918283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082F01AtanRatio) = q11EdgeS001G031082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082F01AtanH0 : Rat := ((1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G031082F01AtanH1 : Rat := ((493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G031082F01AtanH2 : Rat := ((1223521923638343026182972156972763467375370539674917762042331164003746850893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G031082F01AtanH3 : Rat := ((144572463856868323762864832315173069198197368646799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G031082F01AtanH4 : Rat := ((13286940062298603702774911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G031082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F01AtanP1 : Rat := ((1249328162479690999225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G031082F01AtanP2 : Rat := ((1560820857564881193009528803637478950600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G031082F01AtanP3 : Rat := ((1949977453941508533387481128477621448430848719774768220159515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G031082F01AtanP4 : Rat := ((2436161749409571144871721075135137758925150850825349865171469587062624089048250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G031082F01AtanP5 : Rat := ((3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G031082F01AtanP6 : Rat := ((3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G031082F01AtanH6_exact : hsum (-q11EdgeS001G031082F01AtanDown ^ 2) 6 0 = q11EdgeS001G031082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge8 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (-1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082F01AtanH5_exact : hsum (-q11EdgeS001G031082F01AtanDown ^ 2) 5 1 = q11EdgeS001G031082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge8 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (-1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1249328162479690999225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH6)) = q11EdgeS001G031082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F01AtanDown ^ 2) 5 0 q11EdgeS001G031082F01AtanH6 q11EdgeS001G031082F01AtanH5 q11EdgeS001G031082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_90a22aae45773da5 : q11EdgeS001G031082F01AtanH4 = N3.frac (13286940062298603702774911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanH4_exact : hsum (-q11EdgeS001G031082F01AtanDown ^ 2) 4 2 = q11EdgeS001G031082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge8 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (-1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F01AtanH4 = N3.frac (13286940062298603702774911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90a22aae45773da5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1249328162479690999225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1249328162479690999225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH5) = N3.frac (-1249328162479690999225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1249328162479690999225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286940062298603702774911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH5)) = N3.frac (13286940062298603702774911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286940062298603702774911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286940062298603702774911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH5)) = q11EdgeS001G031082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F01AtanDown ^ 2) 4 1 q11EdgeS001G031082F01AtanH5 q11EdgeS001G031082F01AtanH4 q11EdgeS001G031082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6c586e833389c89 : q11EdgeS001G031082F01AtanH3 = N3.frac (144572463856868323762864832315173069198197368646799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanH3_exact : hsum (-q11EdgeS001G031082F01AtanDown ^ 2) 3 3 = q11EdgeS001G031082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge8 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (-1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F01AtanH3 = N3.frac (144572463856868323762864832315173069198197368646799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6c586e833389c89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F01AtanH4 = N3.frac (13286940062298603702774911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90a22aae45773da5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1249328162479690999225 : Int) * (13286940062298603702774911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16599748413009305614280874819849963962850443975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH4) = N3.frac (-16599748413009305614280874819849963962850443975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16599748413009305614280874819849963962850443975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144572463856868323762864832315173069198197368646799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH4)) = N3.frac (144572463856868323762864832315173069198197368646799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144572463856868323762864832315173069198197368646799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144572463856868323762864832315173069198197368646799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH4)) = q11EdgeS001G031082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F01AtanDown ^ 2) 3 2 q11EdgeS001G031082F01AtanH4 q11EdgeS001G031082F01AtanH3 q11EdgeS001G031082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f425183c089077e : q11EdgeS001G031082F01AtanH2 = N3.frac (1223521923638343026182972156972763467375370539674917762042331164003746850893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanH2_exact : hsum (-q11EdgeS001G031082F01AtanDown ^ 2) 2 4 = q11EdgeS001G031082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge8 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (-1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F01AtanH2 = N3.frac (1223521923638343026182972156972763467375370539674917762042331164003746850893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f425183c089077e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F01AtanH3 = N3.frac (144572463856868323762864832315173069198197368646799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6c586e833389c89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1249328162479690999225 : Int) * (144572463856868323762864832315173069198197368646799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-180618450615462843650602208415812818615160171977235187188386698407730775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH3) = N3.frac (-180618450615462843650602208415812818615160171977235187188386698407730775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-180618450615462843650602208415812818615160171977235187188386698407730775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223521923638343026182972156972763467375370539674917762042331164003746850893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH3)) = N3.frac (1223521923638343026182972156972763467375370539674917762042331164003746850893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223521923638343026182972156972763467375370539674917762042331164003746850893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223521923638343026182972156972763467375370539674917762042331164003746850893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH3)) = q11EdgeS001G031082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F01AtanDown ^ 2) 2 3 q11EdgeS001G031082F01AtanH3 q11EdgeS001G031082F01AtanH2 q11EdgeS001G031082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04be87d408f45685 : q11EdgeS001G031082F01AtanH1 = N3.frac (493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanH1_exact : hsum (-q11EdgeS001G031082F01AtanDown ^ 2) 1 5 = q11EdgeS001G031082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge8 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (-1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F01AtanH1 = N3.frac (493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04be87d408f45685
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F01AtanH2 = N3.frac (1223521923638343026182972156972763467375370539674917762042331164003746850893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f425183c089077e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1249328162479690999225 : Int) * (1223521923638343026182972156972763467375370539674917762042331164003746850893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-305716079322541579950092278864195663683087419835176053496957553452781645429750885442962050711585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH2) = N3.frac (-305716079322541579950092278864195663683087419835176053496957553452781645429750885442962050711585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-305716079322541579950092278864195663683087419835176053496957553452781645429750885442962050711585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH2)) = N3.frac (493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH2)) = q11EdgeS001G031082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F01AtanDown ^ 2) 1 4 q11EdgeS001G031082F01AtanH2 q11EdgeS001G031082F01AtanH1 q11EdgeS001G031082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed384664f06492ee : q11EdgeS001G031082F01AtanH0 = N3.frac (1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanH0_exact : hsum (-q11EdgeS001G031082F01AtanDown ^ 2) 0 6 = q11EdgeS001G031082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge8 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (-1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F01AtanH0 = N3.frac (1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed384664f06492ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F01AtanH1 = N3.frac (493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04be87d408f45685
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1249328162479690999225 : Int) * (493107289218407687453299921846302342809541657244551613804269653853479975009898216169861280031637471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-616052823544574821023010705052879487472605772401537183616123458214000768311242751170597577356958753242772020076941959975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH1) = N3.frac (-616052823544574821023010705052879487472605772401537183616123458214000768311242751170597577356958753242772020076941959975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-616052823544574821023010705052879487472605772401537183616123458214000768311242751170597577356958753242772020076941959975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH1)) = N3.frac (1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F01AtanDown ^ 2)) * q11EdgeS001G031082F01AtanH1)) = q11EdgeS001G031082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F01AtanDown ^ 2) 0 5 q11EdgeS001G031082F01AtanH1 q11EdgeS001G031082F01AtanH0 q11EdgeS001G031082F01AtanH1_exact hBridge33
theorem q11EdgeS001G031082F01AtanP0_exact : (q11EdgeS001G031082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d422bb42efb0b2d : q11EdgeS001G031082F01AtanP1 = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanP1_exact : (q11EdgeS001G031082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G031082F01AtanP1 = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d422bb42efb0b2d
  have hBridge2 : q11EdgeS001G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge10 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1249328162479690999225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F01AtanP0 * (q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1249328162479690999225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1249328162479690999225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F01AtanP0 * (q11EdgeS001G031082F01AtanDown ^ 2)) = q11EdgeS001G031082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01AtanDown ^ 2) 0 q11EdgeS001G031082F01AtanP0 q11EdgeS001G031082F01AtanP1 q11EdgeS001G031082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_41ae57b170c4a432 : q11EdgeS001G031082F01AtanP2 = N3.frac (1560820857564881193009528803637478950600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanP2_exact : (q11EdgeS001G031082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G031082F01AtanP2 = N3.frac (1560820857564881193009528803637478950600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41ae57b170c4a432
  have hBridge2 : q11EdgeS001G031082F01AtanP1 = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d422bb42efb0b2d
  have hBridge3 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge10 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1249328162479690999225 : Int) * (1249328162479690999225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1560820857564881193009528803637478950600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F01AtanP1 * (q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (1560820857564881193009528803637478950600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1560820857564881193009528803637478950600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1560820857564881193009528803637478950600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F01AtanP1 * (q11EdgeS001G031082F01AtanDown ^ 2)) = q11EdgeS001G031082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01AtanDown ^ 2) 1 q11EdgeS001G031082F01AtanP1 q11EdgeS001G031082F01AtanP2 q11EdgeS001G031082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b588a7598f1b5fb : q11EdgeS001G031082F01AtanP3 = N3.frac (1949977453941508533387481128477621448430848719774768220159515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanP3_exact : (q11EdgeS001G031082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G031082F01AtanP3 = N3.frac (1949977453941508533387481128477621448430848719774768220159515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b588a7598f1b5fb
  have hBridge2 : q11EdgeS001G031082F01AtanP2 = N3.frac (1560820857564881193009528803637478950600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41ae57b170c4a432
  have hBridge3 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge10 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1560820857564881193009528803637478950600625 : Int) * (1249328162479690999225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1949977453941508533387481128477621448430848719774768220159515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F01AtanP2 * (q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (1949977453941508533387481128477621448430848719774768220159515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1949977453941508533387481128477621448430848719774768220159515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1949977453941508533387481128477621448430848719774768220159515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F01AtanP2 * (q11EdgeS001G031082F01AtanDown ^ 2)) = q11EdgeS001G031082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01AtanDown ^ 2) 2 q11EdgeS001G031082F01AtanP2 q11EdgeS001G031082F01AtanP3 q11EdgeS001G031082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7134914bff78ed8d : q11EdgeS001G031082F01AtanP4 = N3.frac (2436161749409571144871721075135137758925150850825349865171469587062624089048250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanP4_exact : (q11EdgeS001G031082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G031082F01AtanP4 = N3.frac (2436161749409571144871721075135137758925150850825349865171469587062624089048250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7134914bff78ed8d
  have hBridge2 : q11EdgeS001G031082F01AtanP3 = N3.frac (1949977453941508533387481128477621448430848719774768220159515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b588a7598f1b5fb
  have hBridge3 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge10 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1949977453941508533387481128477621448430848719774768220159515625 : Int) * (1249328162479690999225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2436161749409571144871721075135137758925150850825349865171469587062624089048250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F01AtanP3 * (q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (2436161749409571144871721075135137758925150850825349865171469587062624089048250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2436161749409571144871721075135137758925150850825349865171469587062624089048250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2436161749409571144871721075135137758925150850825349865171469587062624089048250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F01AtanP3 * (q11EdgeS001G031082F01AtanDown ^ 2)) = q11EdgeS001G031082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01AtanDown ^ 2) 3 q11EdgeS001G031082F01AtanP3 q11EdgeS001G031082F01AtanP4 q11EdgeS001G031082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e536014fd0d78b2 : q11EdgeS001G031082F01AtanP5 = N3.frac (3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanP5_exact : (q11EdgeS001G031082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G031082F01AtanP5 = N3.frac (3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e536014fd0d78b2
  have hBridge2 : q11EdgeS001G031082F01AtanP4 = N3.frac (2436161749409571144871721075135137758925150850825349865171469587062624089048250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7134914bff78ed8d
  have hBridge3 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge10 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2436161749409571144871721075135137758925150850825349865171469587062624089048250390625 : Int) * (1249328162479690999225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F01AtanP4 * (q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F01AtanP4 * (q11EdgeS001G031082F01AtanDown ^ 2)) = q11EdgeS001G031082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01AtanDown ^ 2) 4 q11EdgeS001G031082F01AtanP4 q11EdgeS001G031082F01AtanP5 q11EdgeS001G031082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d9d86b74fdd6586 : q11EdgeS001G031082F01AtanP6 = N3.frac (3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanP6_exact : (q11EdgeS001G031082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G031082F01AtanP6 = N3.frac (3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6d9d86b74fdd6586
  have hBridge2 : q11EdgeS001G031082F01AtanP5 = N3.frac (3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e536014fd0d78b2
  have hBridge3 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35345836565 : Int) * (35345836565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249328162479690999225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F01AtanDown ^ 2) = (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanDown) := pow_two q11EdgeS001G031082F01AtanDown
  have hBridge10 : (q11EdgeS001G031082F01AtanDown ^ 2) = N3.frac (1249328162479690999225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3043565481893168967478824252837488674951823341521203303677890906828168404247343271761423890366902822265625 : Int) * (1249328162479690999225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F01AtanP5 * (q11EdgeS001G031082F01AtanDown ^ 2)) = N3.frac (3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F01AtanP5 * (q11EdgeS001G031082F01AtanDown ^ 2)) = q11EdgeS001G031082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F01AtanDown ^ 2) 5 q11EdgeS001G031082F01AtanP5 q11EdgeS001G031082F01AtanP6 q11EdgeS001G031082F01AtanP5_exact hBridge19
def q11EdgeS001G031082F01AtanSeries : QI := ⟨((76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Rat) / (693 * 2 ^ 520)), ((76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G031082F01AtanShifted : QI := ⟨((76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Rat) / (693 * 2 ^ 520)), ((76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G031082F01AtanPositive : QI := ⟨((349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139 : Rat) / (66089630126953125 * 2 ^ 520)), ((349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G031082F01AtanValue : QI := ⟨((1691775157767 : Rat) / 1099511627776), ((1691775157769 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3afabfa16535a5fb : q11EdgeS001G031082F01AtanSeries.lo = N3.frac (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2571275cd8a8f62 : q11EdgeS001G031082F01AtanSeries.hi = N3.frac (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanSeries_exact : atser q11EdgeS001G031082F01AtanRatio = q11EdgeS001G031082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082F01AtanRatio q11EdgeS001G031082F01AtanDown q11EdgeS001G031082F01AtanUp q11EdgeS001G031082F01AtanH0 q11EdgeS001G031082F01AtanP6 q11EdgeS001G031082F01AtanSeries
    q11EdgeS001G031082F01AtanDown_exact q11EdgeS001G031082F01AtanUp_exact q11EdgeS001G031082F01AtanH0_exact q11EdgeS001G031082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F01AtanDown = N3.frac (35345836565) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082F01AtanUp = N3.frac (17672918283) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G031082F01AtanH0 = N3.frac (1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed384664f06492ee
  have hBridge7 : q11EdgeS001G031082F01AtanP6 = N3.frac (3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6d9d86b74fdd6586
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35345836565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35345836565 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (35345836565 : Int) * (1788883112690683077810528975493034349423013508658250357208030810624454801289359705127173632245778558431838126157037070949593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (63229570135053361466502135203973682410636937526821729564727926737816444998603259410921671745736702837513053099682483834430623531268045 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanH0) = N3.frac (63229570135053361466502135203973682410636937526821729564727926737816444998603259410921671745736702837513053099682483834430623531268045) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35345836565 : Int) * (3802412070880208033711810144430161745845155877838644574842211730929767488941751840302748039537790360352612423712320234619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (134399435610115028852777651675337542125157947455033836583496726504569317157585605352128912325876896218255894499324201589790599552001953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanP6) = N3.frac (134399435610115028852777651675337542125157947455033836583496726504569317157585605352128912325876896218255894499324201589790599552001953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (134399435610115028852777651675337542125157947455033836583496726504569317157585605352128912325876896218255894499324201589790599552001953125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10338418123855002219444434744256734009627534419617987429499748192659178242891200411702224025067453555250453423024938583830046119384765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanP6) / (13 : Rat)) = N3.frac (10338418123855002219444434744256734009627534419617987429499748192659178242891200411702224025067453555250453423024938583830046119384765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((63229570135053361466502135203973682410636937526821729564727926737816444998603259410921671745736702837513053099682483834430623531268045 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (10338418123855002219444434744256734009627534419617987429499748192659178242891200411702224025067453555250453423024938583830046119384765625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanH0) - ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanP6) / (13 : Rat))) = N3.frac (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((63229570135053361466502135203973682410636937526821729564727926737816444998603259410921671745736702837513053099682483834430623531268045 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (10338418123855002219444434744256734009627534419617987429499748192659178242891200411702224025067453555250453423024938583830046119384765625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (76439859899400064135892779550315211217423425056624139425721096179042976172946169282042968431163674123058043044317346627141468660521000454339198634495215524045 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanH0) + ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanP6) / (13 : Rat))) = N3.frac (76439859899400064135892779550315211217423425056624139425721096179042976172946169282042968431163674123058043044317346627141468660521000454339198634495215524045) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17672918283 : Int) * 1099511627776 - (35345836565 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G031082F01AtanUp - q11EdgeS001G031082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((76439859899400064135892779550315211217423425056624139425721096179042976172946169282042968431163674123058043044317346627141468660521000454339198634495215524045 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanH0) + ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F01AtanUp - q11EdgeS001G031082F01AtanDown)) = N3.frac (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082F01AtanSeries.lo = N3.frac (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3afabfa16535a5fb
  have hBridge52 : q11EdgeS001G031082F01AtanSeries.hi = N3.frac (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2571275cd8a8f62
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanH0) - ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanP6) / (13 : Rat))) = q11EdgeS001G031082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanH0) + ((q11EdgeS001G031082F01AtanDown * q11EdgeS001G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F01AtanUp - q11EdgeS001G031082F01AtanDown)) = q11EdgeS001G031082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cdde69993628dd3e : q11EdgeS001G031082F01AtanShifted.lo = N3.frac (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b81db3e1e0d0395 : q11EdgeS001G031082F01AtanShifted.hi = N3.frac (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanShifted_exact : atanS q11EdgeS001G031082F01AtanReduced = q11EdgeS001G031082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082F01AtanReduced q11EdgeS001G031082F01AtanRatio q11EdgeS001G031082F01AtanIndex q11EdgeS001G031082F01AtanSeries q11EdgeS001G031082F01AtanShifted
    q11EdgeS001G031082F01AtanIndex_exact q11EdgeS001G031082F01AtanRatio_exact q11EdgeS001G031082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F01AtanSeries.lo = N3.frac (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3afabfa16535a5fb
  have hBridge5 : q11EdgeS001G031082F01AtanSeries.hi = N3.frac (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2571275cd8a8f62
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082F01AtanSeries.lo) = N3.frac (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082F01AtanSeries.hi) = N3.frac (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082F01AtanShifted.lo = N3.frac (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdde69993628dd3e
  have hBridge17 : q11EdgeS001G031082F01AtanShifted.hi = N3.frac (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b81db3e1e0d0395
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082F01AtanSeries.lo) = q11EdgeS001G031082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082F01AtanSeries.hi) = q11EdgeS001G031082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_41cdc9ecd2cecc07 : q11EdgeS001G031082F01AtanPositive.lo = N3.frac (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ab3f275e52899a4 : q11EdgeS001G031082F01AtanPositive.hi = N3.frac (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F01AtanPositive_exact : atanP q11EdgeS001G031082F01AtanMagnitude = q11EdgeS001G031082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082F01AtanMagnitude q11EdgeS001G031082F01AtanReduced q11EdgeS001G031082F01AtanShifted q11EdgeS001G031082F01AtanPositive
    q11EdgeS001G031082F01AtanReduced_exact q11EdgeS001G031082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F01AtanMagnitude = N3.frac (782093509640672957909) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (1 : Int) * 25141843590000000000 < (782093509640672957909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756951666050672957908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082F01AtanShifted.lo = N3.frac (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdde69993628dd3e
  have hBridge24 : q11EdgeS001G031082F01AtanShifted.hi = N3.frac (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b81db3e1e0d0395
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (76439859901563435881261762166662658097670089306507917938587921186588371945966551897045066005907046252481042980331106690408603450187545901484945416212474616013 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F01AtanShifted.hi) = N3.frac (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (76439859899400064121563732030652178141273438501084306088377333473452445595659518287017347386516470352438760545573855999564340216208435577150754713027930367795 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F01AtanShifted.lo) = N3.frac (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082F01AtanPositive.lo = N3.frac (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41cdc9ecd2cecc07
  have hBridge46 : q11EdgeS001G031082F01AtanPositive.hi = N3.frac (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ab3f275e52899a4
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F01AtanShifted.hi) = q11EdgeS001G031082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F01AtanShifted.lo) = q11EdgeS001G031082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082F01AtanValue_exact : atanI q11EdgeS001G031082F01AtanArgument = q11EdgeS001G031082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082F01AtanArgument q11EdgeS001G031082F01AtanMagnitude q11EdgeS001G031082F01AtanPositive q11EdgeS001G031082F01AtanValue
    q11EdgeS001G031082F01AtanMagnitude_exact q11EdgeS001G031082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F01AtanArgument = N3.frac (782093509640672957909) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (0 : Int) * 25141843590000000000 ≤ (782093509640672957909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782093509640672957909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F01AtanPositive.lo = N3.frac (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41cdc9ecd2cecc07
  have hBridge10 : q11EdgeS001G031082F01AtanPositive.hi = N3.frac (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ab3f275e52899a4
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1691775157767 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83999528155649587912523730289001826205681850026882622875284432573358193074429941356942187438404459536068760701085781554064421246940355990069360974390373292316365288441380864 rfl
  have hInt13 : (349038941939457111294308209020897509864489942137045968213637685823590818367262548780513597065514216479248147526159618272585422624495359469398309261628181144510626326238995139 : Int) * 1099511627776 < ((1691775157767 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142846440971553043679390315701150795042931443763901767035907659235703879016414005296468429959780698554487686508954131366874334631689501748526305987553383507683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G031082F01AtanPositive.lo) = N3.frac (1691775157767) 1099511627776 := root129_rdn_cert (1691775157767 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1691775157769 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83999530905258024957716224689787930782409649459419996346305342329780373178429879970277259188931014264312749133275361544025616241368664680300380848183533700452188709084725247 rfl
  have hInt17 : (349038941939663426503848699369921973640849766693380666471000994193287836320380199914343350195914589462259833566294355354813361190080004827568199145374714856289580308021370173 : Int) * 1099511627776 ≤ (1691775157769 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142846438221944606634197821300364690466203644331364393564886749479281698912414066683133358209254143826243698076764551376913139637261193058295286113760223099547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G031082F01AtanPositive.hi) = N3.frac (1691775157769) 1099511627776 := root129_rup_cert (1691775157769 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082F01AtanValue.lo = N3.frac (1691775157767) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082F01AtanValue.hi = N3.frac (1691775157769) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691775157767 : Int) * 1099511627776 = (1691775157767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082F01AtanPositive.lo) = q11EdgeS001G031082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691775157769 : Int) * 1099511627776 = (1691775157769 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082F01AtanPositive.hi) = q11EdgeS001G031082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082F01 : EV := ⟨⟨((1760231781271 : Rat) / 1099511627776), ((1760231781277 : Rat) / 1099511627776)⟩, ⟨((748308083143 : Rat) / 549755813888), ((1496616166287 : Rat) / 1099511627776)⟩, ⟨((1691775157767 : Rat) / 1099511627776), ((1691775157769 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082F01AtU_exact : edge q11EdgeS001G031082F01U q11EdgeS001G031082Y = q11EdgeS001G031082F01 := by
  refine q11Edge082_exact q11EdgeS001G031082F01U q11EdgeS001G031082Y q11EdgeS001G031082F01LogArgument q11EdgeS001G031082F01AtanArgument q11EdgeS001G031082F01LogValue q11EdgeS001G031082F01AtanValue q11EdgeS001G031082F01
    q11EdgeS001G031082F01LogArgument_exact q11EdgeS001G031082F01AtanArgument_exact q11EdgeS001G031082F01LogValue_exact q11EdgeS001G031082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F01U = N3.frac (782093509640672957909) (200602689021094205000) := rfl
  have hBridge5 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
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
  have hInt17 : 0 < (200602689021094205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200602689021094204999 rfl
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (782093509640672957909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782093509640672957909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082F01LogValue.lo = N3.frac (748308083143) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G031082F01LogValue.hi = N3.frac (1496616166287) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748308083143 : Int) * (549755813888 : Int) = (748308083143 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.lo) = N3.frac (748308083143) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1496616166287 : Int) * (1099511627776 : Int) = (1496616166287 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.hi) = N3.frac (1496616166287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082F01AtanValue.lo = N3.frac (1691775157767) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082F01AtanValue.hi = N3.frac (1691775157769) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748308083143 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198552269255 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.lo) - (1 : Rat)) = N3.frac (198552269255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (782093509640672957909 : Int) * (198552269255 : Int) * (22056498914182601334019063808000 : Int) = (31057288221752567087629009957559 : Int) * 200602689021094205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.lo) - (1 : Rat))) = N3.frac (31057288221752567087629009957559) (22056498914182601334019063808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1691775157767 : Int) * (344632795534103145844047872 : Int) = (66459916259414824474265625 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082F01AtanValue.lo) = N3.frac (66459916259414824474265625) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22056498914182601334019063808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31057288221752567087629009957559 : Int) * 344632795534103145844047872 + (66459916259414824474265625 : Int) * 22056498914182601334019063808000) * (22056498914182601334019063808000 : Int) = (35310722862355115853982009957559 : Int) * 22056498914182601334019063808000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F01AtanValue.lo)) = N3.frac (35310722862355115853982009957559) (22056498914182601334019063808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1496616166287 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397104538511 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.hi) - (1 : Rat)) = N3.frac (397104538511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (782093509640672957909 : Int) * (397104538511 : Int) * (220564989141826013340190638080000 : Int) = (310572882218307764385930772533499 : Int) * 200602689021094205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.hi) - (1 : Rat))) = N3.frac (310572882218307764385930772533499) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1691775157769 : Int) * (344632795534103145844047872 : Int) = (66459916259493392735484375 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082F01AtanValue.hi) = N3.frac (66459916259493392735484375) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((310572882218307764385930772533499 : Int) * 344632795534103145844047872 + (66459916259493392735484375 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (353107228624383535736640772533499 : Int) * 220564989141826013340190638080000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F01AtanValue.hi)) = N3.frac (353107228624383535736640772533499) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22056498914182601334019063808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1760231781271 : Int) * 22056498914182601334019063808000 ≤ (35310722862355115853982009957559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21773714435986563628288425590784 rfl
  have hInt80 : (35310722862355115853982009957559 : Int) * 1099511627776 < ((1760231781271 : Int)+1) * 22056498914182601334019063808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282784478196037705730638217215 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F01AtanValue.lo))) = N3.frac (1760231781271) 1099511627776 := root129_rdn_cert (1760231781271 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1760231781277 : Int)-1) * 220564989141826013340190638080000 < (353107228624383535736640772533499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30120605250657625500200388788223 rfl
  have hInt84 : (353107228624383535736640772533499 : Int) * 1099511627776 ≤ (1760231781277 : Int) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190444383891168387839990249291776 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F01AtanValue.hi))) = N3.frac (1760231781277) 1099511627776 := root129_rup_cert (1760231781277 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082F01.g.lo = N3.frac (1760231781271) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1760231781271 : Int) * 1099511627776 = (1760231781271 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F01AtanValue.lo))) = q11EdgeS001G031082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082F01.g.hi = N3.frac (1760231781277) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1760231781277 : Int) * 1099511627776 = (1760231781277 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F01AtanValue.hi))) = q11EdgeS001G031082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082F01.l.lo = N3.frac (748308083143) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748308083143 : Int) * 549755813888 = (748308083143 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.lo) = q11EdgeS001G031082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082F01.l.hi = N3.frac (1496616166287) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1496616166287 : Int) * 1099511627776 = (1496616166287 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F01LogValue.hi) = q11EdgeS001G031082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082F01.a.lo = N3.frac (1691775157767) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691775157767 : Int) * 1099511627776 = (1691775157767 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082F01AtanValue.lo = q11EdgeS001G031082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082F01.a.hi = N3.frac (1691775157769) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691775157769 : Int) * 1099511627776 = (1691775157769 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082F01AtanValue.hi = q11EdgeS001G031082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082F01_exact : edge (q11EdgeS001G031082X + frequencyEdge 1) q11EdgeS001G031082Y = q11EdgeS001G031082F01 := by
  rw [q11EdgeS001G031082F01U_exact]
  exact q11EdgeS001G031082F01AtU_exact

end Li2Lean.P0.Q11Data
end
