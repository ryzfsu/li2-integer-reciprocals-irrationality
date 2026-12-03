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
def q11EdgeS001G031082F04U : Rat := ((1383901576703955572909 : Rat) / 200602689021094205000)
def q11EdgeS001G031082F04LogArgument : Rat := ((1915815686302798254149149457797638414722281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082F04AtanArgument : Rat := ((1383901576703955572909 : Rat) / 25141843590000000000)
theorem q11EdgeS001G031082F04U_exact : q11EdgeS001G031082X + frequencyEdge 4 = q11EdgeS001G031082F04U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 2 + (9 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (1383901576703955572909 : Int) * 200602689021094205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G031082X + frequencyEdge 4) = N3.frac (1383901576703955572909) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082F04U = N3.frac (1383901576703955572909) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1383901576703955572909 : Int) * 200602689021094205000 = (1383901576703955572909 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X + frequencyEdge 4) = q11EdgeS001G031082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082F04LogArgument_exact : q11EdgeS001G031082F04U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082F04LogArgument := by
  have hBridge1 : q11EdgeS001G031082F04U = N3.frac (1383901576703955572909) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1383901576703955572909 : Int) * (1383901576703955572909 : Int) * (40241438842493829491079455484582025000000 : Int) = (1915183574003694230061049457797638414722281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082F04U * q11EdgeS001G031082F04U) = N3.frac (1915183574003694230061049457797638414722281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04U ^ 2) = (q11EdgeS001G031082F04U * q11EdgeS001G031082F04U) := pow_two q11EdgeS001G031082F04U
  have hBridge8 : (q11EdgeS001G031082F04U ^ 2) = N3.frac (1915183574003694230061049457797638414722281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1915183574003694230061049457797638414722281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (1915815686302798254149149457797638414722281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082F04U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (1915815686302798254149149457797638414722281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082F04LogArgument = N3.frac (1915815686302798254149149457797638414722281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1915815686302798254149149457797638414722281 : Int) * 40241438842493829491079455484582025000000 = (1915815686302798254149149457797638414722281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082F04U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082F04AtanArgument_exact : q11EdgeS001G031082F04U / q11EdgeS001G031082Y = q11EdgeS001G031082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G031082F04U = N3.frac (1383901576703955572909) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1383901576703955572909 : Int) * 40120537804218841 * (25141843590000000000 : Int) = (1383901576703955572909 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082F04U / q11EdgeS001G031082Y) = N3.frac (1383901576703955572909) (25141843590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082F04AtanArgument = N3.frac (1383901576703955572909) (25141843590000000000) := rfl
  have hInt10 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1383901576703955572909 : Int) * 25141843590000000000 = (1383901576703955572909 : Int) * 25141843590000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082F04U / q11EdgeS001G031082Y) = q11EdgeS001G031082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082F04LogK : Int := 6
def q11EdgeS001G031082F04LogDown : Rat := ((817899752545 : Rat) / 1099511627776)
def q11EdgeS001G031082F04LogUp : Rat := ((408949876273 : Rat) / 549755813888)
def q11EdgeS001G031082F04LogY : Rat := ((-281611875231 : Rat) / 1917411380321)
theorem q11EdgeS001G031082F04LogK_exact : logRed q11EdgeS001G031082F04LogArgument = q11EdgeS001G031082F04LogK := by
  have hBridge1 : q11EdgeS001G031082F04LogArgument = N3.frac (1915815686302798254149149457797638414722281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15051139849139344917110719736989687915879 : Int) * 1915815686302798254149149457797638414722281 + (716555139406921940035721661158867449643819 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082F04LogArgument.num = (1915815686302798254149149457797638414722281 : Int) ∧ q11EdgeS001G031082F04LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (-15051139849139344917110719736989687915879) (716555139406921940035721661158867449643819) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1915815686302798254149149457797638414722281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1915815686302798254149149457797638414722281 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1915815686302798254149149457797638414722281 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2575452085919605087429085151013249600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1915815686302798254149149457797638414722281 : Int) * 1 * (2575452085919605087429085151013249600000000 : Int) = (1915815686302798254149149457797638414722281 : Int) * 40241438842493829491079455484582025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082F04LogArgument / pow2z (6 : Int)) = N3.frac (1915815686302798254149149457797638414722281) (2575452085919605087429085151013249600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2575452085919605087429085151013249600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575452085919605087429085151013249599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1915815686302798254149149457797638414722281 : Int) * 3 ≤ (4 : Int) * 2575452085919605087429085151013249600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4554361284770025587268892230660083155833157 rfl
  have hBridge42 : (q11EdgeS001G031082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2575452085919605087429085151013249600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575452085919605087429085151013249599999999 rfl
  have hInt45 : (2 : Int) * 2575452085919605087429085151013249600000000 ≤ (1915815686302798254149149457797638414722281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596542887069184587589278071366416044166843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G031082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1915815686302798254149149457797638414722281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS001G031082F04LogDown_exact : rdn (q11EdgeS001G031082F04LogArgument / pow2z q11EdgeS001G031082F04LogK) = q11EdgeS001G031082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogArgument = N3.frac (1915815686302798254149149457797638414722281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2575452085919605087429085151013249600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1915815686302798254149149457797638414722281 : Int) * 1 * (2575452085919605087429085151013249600000000 : Int) = (1915815686302798254149149457797638414722281 : Int) * 40241438842493829491079455484582025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F04LogArgument / pow2z q11EdgeS001G031082F04LogK) = N3.frac (1915815686302798254149149457797638414722281) (2575452085919605087429085151013249600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2575452085919605087429085151013249600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817899752545 : Int) * 2575452085919605087429085151013249600000000 ≤ (1915815686302798254149149457797638414722281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435215870890430979518425523643113285677056 rfl
  have hInt18 : (1915815686302798254149149457797638414722281 : Int) * 1099511627776 < ((817899752545 : Int)+1) * 2575452085919605087429085151013249600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2140236215029174107910659627370136314322943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082F04LogArgument / pow2z q11EdgeS001G031082F04LogK)) = N3.frac (817899752545) 1099511627776 := root129_rdn_cert (817899752545 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F04LogDown = N3.frac (817899752545) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817899752545 : Int) * 1099511627776 = (817899752545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082F04LogArgument / pow2z q11EdgeS001G031082F04LogK)) = q11EdgeS001G031082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F04LogUp_exact : rup (q11EdgeS001G031082F04LogArgument / pow2z q11EdgeS001G031082F04LogK) = q11EdgeS001G031082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogArgument = N3.frac (1915815686302798254149149457797638414722281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2575452085919605087429085151013249600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1915815686302798254149149457797638414722281 : Int) * 1 * (2575452085919605087429085151013249600000000 : Int) = (1915815686302798254149149457797638414722281 : Int) * 40241438842493829491079455484582025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F04LogArgument / pow2z q11EdgeS001G031082F04LogK) = N3.frac (1915815686302798254149149457797638414722281) (2575452085919605087429085151013249600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2575452085919605087429085151013249600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817899752546 : Int)-1) * 2575452085919605087429085151013249600000000 < (1915815686302798254149149457797638414722281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435215870890430979518425523643113285677055 rfl
  have hInt18 : (1915815686302798254149149457797638414722281 : Int) * 1099511627776 ≤ (817899752546 : Int) * 2575452085919605087429085151013249600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140236215029174107910659627370136314322944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082F04LogArgument / pow2z q11EdgeS001G031082F04LogK)) = N3.frac (817899752546) 1099511627776 := root129_rup_cert (817899752546 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F04LogUp = N3.frac (408949876273) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817899752546 : Int) * 549755813888 = (408949876273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082F04LogArgument / pow2z q11EdgeS001G031082F04LogK)) = q11EdgeS001G031082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F04LogY_exact : logCoordinate q11EdgeS001G031082F04LogDown = q11EdgeS001G031082F04LogY := by
  have hBridge1 : q11EdgeS001G031082F04LogDown = N3.frac (817899752545) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817899752545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281611875231 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082F04LogDown - (1 : Rat)) = N3.frac (-281611875231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817899752545 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917411380321 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082F04LogDown + (1 : Rat)) = N3.frac (1917411380321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281611875231 : Int) * 1099511627776 * (1917411380321 : Int) = (-281611875231 : Int) * 1099511627776 * (1917411380321 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082F04LogDown - (1 : Rat)) / (q11EdgeS001G031082F04LogDown + (1 : Rat))) = N3.frac (-281611875231) (1917411380321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082F04LogDown = ((q11EdgeS001G031082F04LogDown - (1 : Rat)) / (q11EdgeS001G031082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082F04LogDown = N3.frac (-281611875231) (1917411380321) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt23 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281611875231 : Int) * 1917411380321 = (-281611875231 : Int) * 1917411380321 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082F04LogDown = q11EdgeS001G031082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082F04LogH0 : Rat := ((260475000505325905812426806742861162548469449309997952995305416256495237110626186272763952387967153796520158406755260518305292 : Rat) / 258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385)
def q11EdgeS001G031082F04LogH1 : Rat := ((71261496022156761927552108038396655386633714397294960464177451141406454776054862867892567160930361761 : Rat) / 211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955)
def q11EdgeS001G031082F04LogH2 : Rat := ((3886293226658648331503788383823862572837449370038547744920497244800565656672 : Rat) / 19131654691060336810267752742293514978074286227862095826930485863486169499585)
def q11EdgeS001G031082F04LogH3 : Rat := ((151218966597489999541562869230953910662278191665591 : Rat) / 1040763200439190446046592213160433673668060894911437)
def q11EdgeS001G031082F04LogH4 : Rat := ((41154877649669390368423700 : Rat) / 363970173737063768100241059)
def q11EdgeS001G031082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F04LogP1 : Rat := ((79305248271120311303361 : Rat) / 3676466401384482506063041)
def q11EdgeS001G031082F04LogP2 : Rat := ((6289322403344031125006717878287378422569896321 : Rat) / 13516405200508966831773924846239398359325466167681)
def q11EdgeS001G031082F04LogP3 : Rat := ((498776274654317465570213055209964215435451552648169723436502148834881 : Rat) / 49692609587169706000695461668294844098894249942498950199819443801262777921)
def q11EdgeS001G031082F04LogP4 : Rat := ((39555576293205139732786445969800260713864984404028736401341882627673015571189952740689335041 : Rat) / 182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761)
def q11EdgeS001G031082F04LogP5 : Rat := ((3136964798439874479780906679708132708772491955146364613484261734433893701568760900991023710204345292067375118372801 : Rat) / 671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201)
def q11EdgeS001G031082F04LogP6 : Rat := ((248777772158039131408599651877791425011376210575496615761005877478594230164864365635660651674563166269549529359577306953394604345802284161 : Rat) / 2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241)
theorem q11EdgeS001G031082F04LogH6_exact : hsum (q11EdgeS001G031082F04LogY ^ 2) 6 0 = q11EdgeS001G031082F04LogH6 := by
  have hBridge1 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt2 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge6 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge8 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082F04LogH5_exact : hsum (q11EdgeS001G031082F04LogY ^ 2) 5 1 = q11EdgeS001G031082F04LogH5 := by
  have hBridge1 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt2 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge6 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge8 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79305248271120311303361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3676466401384482506063041 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH6)) = q11EdgeS001G031082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 5 0 q11EdgeS001G031082F04LogH6 q11EdgeS001G031082F04LogH5 q11EdgeS001G031082F04LogH6_exact hBridge32
theorem q11EdgeS001G031082F04LogH4_exact : hsum (q11EdgeS001G031082F04LogY ^ 2) 4 2 = q11EdgeS001G031082F04LogH4 := by
  have hBridge1 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt2 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge6 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge8 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogH4 = N3.frac (41154877649669390368423700) (363970173737063768100241059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40441130415229307566693451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79305248271120311303361 : Int) * (1 : Int) * (40441130415229307566693451 : Int) = (79305248271120311303361 : Int) * 3676466401384482506063041 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH5) = N3.frac (79305248271120311303361) (40441130415229307566693451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40441130415229307566693451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363970173737063768100241059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40441130415229307566693451 + (79305248271120311303361 : Int) * 9) * (363970173737063768100241059 : Int) = (41154877649669390368423700 : Int) * 9 * 40441130415229307566693451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH5)) = N3.frac (41154877649669390368423700) (363970173737063768100241059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363970173737063768100241059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363970173737063768100241059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41154877649669390368423700 : Int) * 363970173737063768100241059 = (41154877649669390368423700 : Int) * 363970173737063768100241059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH5)) = q11EdgeS001G031082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 4 1 q11EdgeS001G031082F04LogH5 q11EdgeS001G031082F04LogH4 q11EdgeS001G031082F04LogH5_exact hBridge32
theorem q11EdgeS001G031082F04LogH3_exact : hsum (q11EdgeS001G031082F04LogY ^ 2) 3 3 = q11EdgeS001G031082F04LogH3 := by
  have hBridge1 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt2 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge6 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge8 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogH3 = N3.frac (151218966597489999541562869230953910662278191665591) (1040763200439190446046592213160433673668060894911437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F04LogH4 = N3.frac (41154877649669390368423700) (363970173737063768100241059) := rfl
  have hInt19 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363970173737063768100241059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148680457205598635149513173308633381952580127844491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79305248271120311303361 : Int) * (41154877649669390368423700 : Int) * (148680457205598635149513173308633381952580127844491 : Int) = (362644198841623484578527988902932672814009117300 : Int) * 3676466401384482506063041 * 363970173737063768100241059 := rfl
  have hBridge23 : ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH4) = N3.frac (362644198841623484578527988902932672814009117300) (148680457205598635149513173308633381952580127844491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148680457205598635149513173308633381952580127844491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1040763200439190446046592213160433673668060894911437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148680457205598635149513173308633381952580127844491 + (362644198841623484578527988902932672814009117300 : Int) * 7) * (1040763200439190446046592213160433673668060894911437 : Int) = (151218966597489999541562869230953910662278191665591 : Int) * 7 * 148680457205598635149513173308633381952580127844491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH4)) = N3.frac (151218966597489999541562869230953910662278191665591) (1040763200439190446046592213160433673668060894911437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1040763200439190446046592213160433673668060894911437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1040763200439190446046592213160433673668060894911437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151218966597489999541562869230953910662278191665591 : Int) * 1040763200439190446046592213160433673668060894911437 = (151218966597489999541562869230953910662278191665591 : Int) * 1040763200439190446046592213160433673668060894911437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH4)) = q11EdgeS001G031082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 3 2 q11EdgeS001G031082F04LogH4 q11EdgeS001G031082F04LogH3 q11EdgeS001G031082F04LogH4_exact hBridge32
theorem q11EdgeS001G031082F04LogH2_exact : hsum (q11EdgeS001G031082F04LogY ^ 2) 2 4 = q11EdgeS001G031082F04LogH2 := by
  have hBridge1 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt2 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge6 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge8 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogH2 = N3.frac (3886293226658648331503788383823862572837449370038547744920497244800565656672) (19131654691060336810267752742293514978074286227862095826930485863486169499585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F04LogH3 = N3.frac (151218966597489999541562869230953910662278191665591) (1040763200439190446046592213160433673668060894911437) := rfl
  have hInt19 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1040763200439190446046592213160433673668060894911437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3826330938212067362053550548458702995614857245572419165386097172697233899917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79305248271120311303361 : Int) * (151218966597489999541562869230953910662278191665591 : Int) * (3826330938212067362053550548458702995614857245572419165386097172697233899917 : Int) = (11992457689316193890047567073031915444518424893225715906880014420666351351 : Int) * 3676466401384482506063041 * 1040763200439190446046592213160433673668060894911437 := rfl
  have hBridge23 : ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH3) = N3.frac (11992457689316193890047567073031915444518424893225715906880014420666351351) (3826330938212067362053550548458702995614857245572419165386097172697233899917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3826330938212067362053550548458702995614857245572419165386097172697233899917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19131654691060336810267752742293514978074286227862095826930485863486169499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3826330938212067362053550548458702995614857245572419165386097172697233899917 + (11992457689316193890047567073031915444518424893225715906880014420666351351 : Int) * 5) * (19131654691060336810267752742293514978074286227862095826930485863486169499585 : Int) = (3886293226658648331503788383823862572837449370038547744920497244800565656672 : Int) * 5 * 3826330938212067362053550548458702995614857245572419165386097172697233899917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH3)) = N3.frac (3886293226658648331503788383823862572837449370038547744920497244800565656672) (19131654691060336810267752742293514978074286227862095826930485863486169499585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19131654691060336810267752742293514978074286227862095826930485863486169499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19131654691060336810267752742293514978074286227862095826930485863486169499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3886293226658648331503788383823862572837449370038547744920497244800565656672 : Int) * 19131654691060336810267752742293514978074286227862095826930485863486169499585 = (3886293226658648331503788383823862572837449370038547744920497244800565656672 : Int) * 19131654691060336810267752742293514978074286227862095826930485863486169499585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH3)) = q11EdgeS001G031082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 2 3 q11EdgeS001G031082F04LogH3 q11EdgeS001G031082F04LogH2 q11EdgeS001G031082F04LogH3_exact hBridge32
theorem q11EdgeS001G031082F04LogH1_exact : hsum (q11EdgeS001G031082F04LogY ^ 2) 1 5 = q11EdgeS001G031082F04LogH1 := by
  have hBridge1 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt2 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge6 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge8 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogH1 = N3.frac (71261496022156761927552108038396655386633714397294960464177451141406454776054862867892567160930361761) (211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F04LogH2 = N3.frac (3886293226658648331503788383823862572837449370038547744920497244800565656672) (19131654691060336810267752742293514978074286227862095826930485863486169499585) := rfl
  have hInt19 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19131654691060336810267752742293514978074286227862095826930485863486169499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70336885674573149887444517508212646295281837225737487469934728943753404769031497048446238371433337985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79305248271120311303361 : Int) * (3886293226658648331503788383823862572837449370038547744920497244800565656672 : Int) * (70336885674573149887444517508212646295281837225737487469934728943753404769031497048446238371433337985 : Int) = (308203449194537346702530176728003030450625723852490998080907399217683335674455273148776263165674592 : Int) * 3676466401384482506063041 * 19131654691060336810267752742293514978074286227862095826930485863486169499585 := rfl
  have hBridge23 : ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH2) = N3.frac (308203449194537346702530176728003030450625723852490998080907399217683335674455273148776263165674592) (70336885674573149887444517508212646295281837225737487469934728943753404769031497048446238371433337985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70336885674573149887444517508212646295281837225737487469934728943753404769031497048446238371433337985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70336885674573149887444517508212646295281837225737487469934728943753404769031497048446238371433337985 + (308203449194537346702530176728003030450625723852490998080907399217683335674455273148776263165674592 : Int) * 3) * (211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955 : Int) = (71261496022156761927552108038396655386633714397294960464177451141406454776054862867892567160930361761 : Int) * 3 * 70336885674573149887444517508212646295281837225737487469934728943753404769031497048446238371433337985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH2)) = N3.frac (71261496022156761927552108038396655386633714397294960464177451141406454776054862867892567160930361761) (211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71261496022156761927552108038396655386633714397294960464177451141406454776054862867892567160930361761 : Int) * 211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955 = (71261496022156761927552108038396655386633714397294960464177451141406454776054862867892567160930361761 : Int) * 211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH2)) = q11EdgeS001G031082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 1 4 q11EdgeS001G031082F04LogH2 q11EdgeS001G031082F04LogH1 q11EdgeS001G031082F04LogH2_exact hBridge32
theorem q11EdgeS001G031082F04LogH0_exact : hsum (q11EdgeS001G031082F04LogY ^ 2) 0 6 = q11EdgeS001G031082F04LogH0 := by
  have hBridge1 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt2 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge6 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge8 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F04LogH0 = N3.frac (260475000505325905812426806742861162548469449309997952995305416256495237110626186272763952387967153796520158406755260518305292) (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F04LogH1 = N3.frac (71261496022156761927552108038396655386633714397294960464177451141406454776054862867892567160930361761) (211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955) := rfl
  have hInt19 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79305248271120311303361 : Int) * (71261496022156761927552108038396655386633714397294960464177451141406454776054862867892567160930361761 : Int) * (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 : Int) = (1883803544736198161670613613412074910995786267286217677995388450611804459611524704447948192392800742637468508163941048392907 : Int) * 3676466401384482506063041 * 211010657023719449662333552524637938885845511677212462409804186831260214307094491145338715114300013955 := rfl
  have hBridge23 : ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH1) = N3.frac (1883803544736198161670613613412074910995786267286217677995388450611804459611524704447948192392800742637468508163941048392907) (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 + (1883803544736198161670613613412074910995786267286217677995388450611804459611524704447948192392800742637468508163941048392907 : Int) * 1) * (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 : Int) = (260475000505325905812426806742861162548469449309997952995305416256495237110626186272763952387967153796520158406755260518305292 : Int) * 1 * 258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH1)) = N3.frac (260475000505325905812426806742861162548469449309997952995305416256495237110626186272763952387967153796520158406755260518305292) (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260475000505325905812426806742861162548469449309997952995305416256495237110626186272763952387967153796520158406755260518305292 : Int) * 258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 = (260475000505325905812426806742861162548469449309997952995305416256495237110626186272763952387967153796520158406755260518305292 : Int) * 258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F04LogY ^ 2) * q11EdgeS001G031082F04LogH1)) = q11EdgeS001G031082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 0 5 q11EdgeS001G031082F04LogH1 q11EdgeS001G031082F04LogH0 q11EdgeS001G031082F04LogH1_exact hBridge32
theorem q11EdgeS001G031082F04LogP0_exact : (q11EdgeS001G031082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F04LogP0 := by
  have hBridge1 : q11EdgeS001G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082F04LogP1_exact : (q11EdgeS001G031082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F04LogP1 := by
  have hBridge1 : q11EdgeS001G031082F04LogP1 = N3.frac (79305248271120311303361) (3676466401384482506063041) := rfl
  have hBridge2 : q11EdgeS001G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt4 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge8 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge10 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79305248271120311303361 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1 * 3676466401384482506063041 := rfl
  have hBridge15 : (q11EdgeS001G031082F04LogP0 * (q11EdgeS001G031082F04LogY ^ 2)) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79305248271120311303361 : Int) * 3676466401384482506063041 = (79305248271120311303361 : Int) * 3676466401384482506063041 := rfl
  have hBridge19 : (q11EdgeS001G031082F04LogP0 * (q11EdgeS001G031082F04LogY ^ 2)) = q11EdgeS001G031082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 0 q11EdgeS001G031082F04LogP0 q11EdgeS001G031082F04LogP1 q11EdgeS001G031082F04LogP0_exact hBridge19
theorem q11EdgeS001G031082F04LogP2_exact : (q11EdgeS001G031082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F04LogP2 := by
  have hBridge1 : q11EdgeS001G031082F04LogP2 = N3.frac (6289322403344031125006717878287378422569896321) (13516405200508966831773924846239398359325466167681) := rfl
  have hBridge2 : q11EdgeS001G031082F04LogP1 = N3.frac (79305248271120311303361) (3676466401384482506063041) := rfl
  have hBridge3 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt4 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge8 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge10 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge9.trans hBridge8
  have hInt11 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13516405200508966831773924846239398359325466167681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79305248271120311303361 : Int) * (79305248271120311303361 : Int) * (13516405200508966831773924846239398359325466167681 : Int) = (6289322403344031125006717878287378422569896321 : Int) * 3676466401384482506063041 * 3676466401384482506063041 := rfl
  have hBridge15 : (q11EdgeS001G031082F04LogP1 * (q11EdgeS001G031082F04LogY ^ 2)) = N3.frac (6289322403344031125006717878287378422569896321) (13516405200508966831773924846239398359325466167681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13516405200508966831773924846239398359325466167681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13516405200508966831773924846239398359325466167681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6289322403344031125006717878287378422569896321 : Int) * 13516405200508966831773924846239398359325466167681 = (6289322403344031125006717878287378422569896321 : Int) * 13516405200508966831773924846239398359325466167681 := rfl
  have hBridge19 : (q11EdgeS001G031082F04LogP1 * (q11EdgeS001G031082F04LogY ^ 2)) = q11EdgeS001G031082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 1 q11EdgeS001G031082F04LogP1 q11EdgeS001G031082F04LogP2 q11EdgeS001G031082F04LogP1_exact hBridge19
theorem q11EdgeS001G031082F04LogP3_exact : (q11EdgeS001G031082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F04LogP3 := by
  have hBridge1 : q11EdgeS001G031082F04LogP3 = N3.frac (498776274654317465570213055209964215435451552648169723436502148834881) (49692609587169706000695461668294844098894249942498950199819443801262777921) := rfl
  have hBridge2 : q11EdgeS001G031082F04LogP2 = N3.frac (6289322403344031125006717878287378422569896321) (13516405200508966831773924846239398359325466167681) := rfl
  have hBridge3 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt4 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge8 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge10 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge9.trans hBridge8
  have hInt11 : (13516405200508966831773924846239398359325466167681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49692609587169706000695461668294844098894249942498950199819443801262777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6289322403344031125006717878287378422569896321 : Int) * (79305248271120311303361 : Int) * (49692609587169706000695461668294844098894249942498950199819443801262777921 : Int) = (498776274654317465570213055209964215435451552648169723436502148834881 : Int) * 13516405200508966831773924846239398359325466167681 * 3676466401384482506063041 := rfl
  have hBridge15 : (q11EdgeS001G031082F04LogP2 * (q11EdgeS001G031082F04LogY ^ 2)) = N3.frac (498776274654317465570213055209964215435451552648169723436502148834881) (49692609587169706000695461668294844098894249942498950199819443801262777921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49692609587169706000695461668294844098894249942498950199819443801262777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49692609587169706000695461668294844098894249942498950199819443801262777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (498776274654317465570213055209964215435451552648169723436502148834881 : Int) * 49692609587169706000695461668294844098894249942498950199819443801262777921 = (498776274654317465570213055209964215435451552648169723436502148834881 : Int) * 49692609587169706000695461668294844098894249942498950199819443801262777921 := rfl
  have hBridge19 : (q11EdgeS001G031082F04LogP2 * (q11EdgeS001G031082F04LogY ^ 2)) = q11EdgeS001G031082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 2 q11EdgeS001G031082F04LogP2 q11EdgeS001G031082F04LogP3 q11EdgeS001G031082F04LogP2_exact hBridge19
theorem q11EdgeS001G031082F04LogP4_exact : (q11EdgeS001G031082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F04LogP4 := by
  have hBridge1 : q11EdgeS001G031082F04LogP4 = N3.frac (39555576293205139732786445969800260713864984404028736401341882627673015571189952740689335041) (182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761) := rfl
  have hBridge2 : q11EdgeS001G031082F04LogP3 = N3.frac (498776274654317465570213055209964215435451552648169723436502148834881) (49692609587169706000695461668294844098894249942498950199819443801262777921) := rfl
  have hBridge3 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt4 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge8 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge10 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge9.trans hBridge8
  have hInt11 : (49692609587169706000695461668294844098894249942498950199819443801262777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (498776274654317465570213055209964215435451552648169723436502148834881 : Int) * (79305248271120311303361 : Int) * (182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761 : Int) = (39555576293205139732786445969800260713864984404028736401341882627673015571189952740689335041 : Int) * 49692609587169706000695461668294844098894249942498950199819443801262777921 * 3676466401384482506063041 := rfl
  have hBridge15 : (q11EdgeS001G031082F04LogP3 * (q11EdgeS001G031082F04LogY ^ 2)) = N3.frac (39555576293205139732786445969800260713864984404028736401341882627673015571189952740689335041) (182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39555576293205139732786445969800260713864984404028736401341882627673015571189952740689335041 : Int) * 182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761 = (39555576293205139732786445969800260713864984404028736401341882627673015571189952740689335041 : Int) * 182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761 := rfl
  have hBridge19 : (q11EdgeS001G031082F04LogP3 * (q11EdgeS001G031082F04LogY ^ 2)) = q11EdgeS001G031082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 3 q11EdgeS001G031082F04LogP3 q11EdgeS001G031082F04LogP4 q11EdgeS001G031082F04LogP3_exact hBridge19
theorem q11EdgeS001G031082F04LogP5_exact : (q11EdgeS001G031082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F04LogP5 := by
  have hBridge1 : q11EdgeS001G031082F04LogP5 = N3.frac (3136964798439874479780906679708132708772491955146364613484261734433893701568760900991023710204345292067375118372801) (671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201) := rfl
  have hBridge2 : q11EdgeS001G031082F04LogP4 = N3.frac (39555576293205139732786445969800260713864984404028736401341882627673015571189952740689335041) (182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761) := rfl
  have hBridge3 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt4 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge8 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge10 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge9.trans hBridge8
  have hInt11 : (182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39555576293205139732786445969800260713864984404028736401341882627673015571189952740689335041 : Int) * (79305248271120311303361 : Int) * (671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201 : Int) = (3136964798439874479780906679708132708772491955146364613484261734433893701568760900991023710204345292067375118372801 : Int) * 182693209544345843863492253268084795572160616170746720701129166087671181218263628697262956808917761 * 3676466401384482506063041 := rfl
  have hBridge15 : (q11EdgeS001G031082F04LogP4 * (q11EdgeS001G031082F04LogY ^ 2)) = N3.frac (3136964798439874479780906679708132708772491955146364613484261734433893701568760900991023710204345292067375118372801) (671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3136964798439874479780906679708132708772491955146364613484261734433893701568760900991023710204345292067375118372801 : Int) * 671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201 = (3136964798439874479780906679708132708772491955146364613484261734433893701568760900991023710204345292067375118372801 : Int) * 671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201 := rfl
  have hBridge19 : (q11EdgeS001G031082F04LogP4 * (q11EdgeS001G031082F04LogY ^ 2)) = q11EdgeS001G031082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 4 q11EdgeS001G031082F04LogP4 q11EdgeS001G031082F04LogP5 q11EdgeS001G031082F04LogP4_exact hBridge19
theorem q11EdgeS001G031082F04LogP6_exact : (q11EdgeS001G031082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F04LogP6 := by
  have hBridge1 : q11EdgeS001G031082F04LogP6 = N3.frac (248777772158039131408599651877791425011376210575496615761005877478594230164864365635660651674563166269549529359577306953394604345802284161) (2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241) := rfl
  have hBridge2 : q11EdgeS001G031082F04LogP5 = N3.frac (3136964798439874479780906679708132708772491955146364613484261734433893701568760900991023710204345292067375118372801) (671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201) := rfl
  have hBridge3 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hInt4 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge8 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge10 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge9.trans hBridge8
  have hInt11 : (671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3136964798439874479780906679708132708772491955146364613484261734433893701568760900991023710204345292067375118372801 : Int) * (79305248271120311303361 : Int) * (2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241 : Int) = (248777772158039131408599651877791425011376210575496615761005877478594230164864365635660651674563166269549529359577306953394604345802284161 : Int) * 671665446650882357534431670466101526331100423487562948876129942352943980911726393683937673235258059880214778957380050571201 * 3676466401384482506063041 := rfl
  have hBridge15 : (q11EdgeS001G031082F04LogP5 * (q11EdgeS001G031082F04LogY ^ 2)) = N3.frac (248777772158039131408599651877791425011376210575496615761005877478594230164864365635660651674563166269549529359577306953394604345802284161) (2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (248777772158039131408599651877791425011376210575496615761005877478594230164864365635660651674563166269549529359577306953394604345802284161 : Int) * 2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241 = (248777772158039131408599651877791425011376210575496615761005877478594230164864365635660651674563166269549529359577306953394604345802284161 : Int) * 2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241 := rfl
  have hBridge19 : (q11EdgeS001G031082F04LogP5 * (q11EdgeS001G031082F04LogY ^ 2)) = q11EdgeS001G031082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04LogY ^ 2) 5 q11EdgeS001G031082F04LogP5 q11EdgeS001G031082F04LogP6 q11EdgeS001G031082F04LogP5_exact hBridge19
def q11EdgeS001G031082F04LogPositive : QI := ⟨((4247415039957 : Rat) / 1099511627776), ((2123707520013 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082F04LogPositive_exact : logPos q11EdgeS001G031082F04LogArgument q11EdgeS001G031082F04LogK = q11EdgeS001G031082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082F04LogArgument q11EdgeS001G031082F04LogK q11EdgeS001G031082F04LogDown q11EdgeS001G031082F04LogUp q11EdgeS001G031082F04LogY q11EdgeS001G031082F04LogH0 q11EdgeS001G031082F04LogP6 q11EdgeS001G031082F04LogPositive
    q11EdgeS001G031082F04LogDown_exact q11EdgeS001G031082F04LogUp_exact q11EdgeS001G031082F04LogY_exact q11EdgeS001G031082F04LogH0_exact q11EdgeS001G031082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F04LogDown = N3.frac (817899752545) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082F04LogUp = N3.frac (408949876273) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G031082F04LogY = N3.frac (-281611875231) (1917411380321) := rfl
  have hBridge7 : q11EdgeS001G031082F04LogH0 = N3.frac (260475000505325905812426806742861162548469449309997952995305416256495237110626186272763952387967153796520158406755260518305292) (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385) := rfl
  have hBridge8 : q11EdgeS001G031082F04LogP6 = N3.frac (248777772158039131408599651877791425011376210575496615761005877478594230164864365635660651674563166269549529359577306953394604345802284161) (2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817899752545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817899752544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917411380321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917411380320 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281611875231 : Int) * 1 < (0 : Int) * 1917411380321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281611875230 rfl
  have hBridge16 : q11EdgeS001G031082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082F04LogY) = N3.frac (281611875231) (1917411380321) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281611875231) (1917411380321))
  have hInt18 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281611875231 : Int) * (260475000505325905812426806742861162548469449309997952995305416256495237110626186272763952387967153796520158406755260518305292 : Int) * (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 : Int) = (-73352853343100500938641195589790367207555188549102422579779351611562655806543422512926967093394630620671822811219518172633890282271022452 : Int) * 1917411380321 * 258591196960589707650756193129449087637473663042711735317310027805883432651014661568316004195574353053882689898591319469912385 := rfl
  have hBridge22 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0) = N3.frac (-73352853343100500938641195589790367207555188549102422579779351611562655806543422512926967093394630620671822811219518172633890282271022452) (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73352853343100500938641195589790367207555188549102422579779351611562655806543422512926967093394630620671822811219518172633890282271022452 : Int) * (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 : Int) = (-146705706686201001877282391179580734415110377098204845159558703223125311613086845025853934186789261241343645622439036345267780564542044904 : Int) * 1 * 495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) = N3.frac (-146705706686201001877282391179580734415110377098204845159558703223125311613086845025853934186789261241343645622439036345267780564542044904) (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4734770237253052639231931150283962957367249064026947990882640285677436836987862801834718932886027710229744188203164430081099483613637473521236509000091893979361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281611875231 : Int) * (248777772158039131408599651877791425011376210575496615761005877478594230164864365635660651674563166269549529359577306953394604345802284161 : Int) * (4734770237253052639231931150283962957367249064026947990882640285677436836987862801834718932886027710229744188203164430081099483613637473521236509000091893979361 : Int) = (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191 : Int) * 1917411380321 * 2469355447582870578643290254457270815659008518140956405797170808184389208934742979238324139158142297851585980778316508297379503635875287677765082241 := rfl
  have hBridge32 : ((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) = N3.frac (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191) (4734770237253052639231931150283962957367249064026947990882640285677436836987862801834718932886027710229744188203164430081099483613637473521236509000091893979361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917411380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281611875231 : Int) * (-281611875231 : Int) * (3676466401384482506063041 : Int) = (79305248271120311303361 : Int) * 1917411380321 * 1917411380321 := rfl
  have hBridge37 : (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) = N3.frac (79305248271120311303361) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082F04LogY ^ 2) = (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogY) := pow_two q11EdgeS001G031082F04LogY
  have hBridge39 : (q11EdgeS001G031082F04LogY ^ 2) = N3.frac (79305248271120311303361) (3676466401384482506063041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3676466401384482506063041 - (79305248271120311303361 : Int) * 1) * (3676466401384482506063041 : Int) = (3597161153113362194759680 : Int) * 1 * 3676466401384482506063041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2)) = N3.frac (3597161153113362194759680) (3676466401384482506063041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4734770237253052639231931150283962957367249064026947990882640285677436836987862801834718932886027710229744188203164430081099483613637473521236509000091893979361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3676466401384482506063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4632636261805687784570474136136015593376408233219253853107771558203512914058985374530808551983009755609791323877892415248780301787515204545990968344803834593280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3597161153113362194759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191 : Int) * 3676466401384482506063041 * (4632636261805687784570474136136015593376408233219253853107771558203512914058985374530808551983009755609791323877892415248780301787515204545990968344803834593280 : Int) = (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191 : Int) * 4734770237253052639231931150283962957367249064026947990882640285677436836987862801834718932886027710229744188203164430081099483613637473521236509000091893979361 * (3597161153113362194759680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))) = N3.frac (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191) (4632636261805687784570474136136015593376408233219253853107771558203512914058985374530808551983009755609791323877892415248780301787515204545990968344803834593280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4632636261805687784570474136136015593376408233219253853107771558203512914058985374530808551983009755609791323877892415248780301787515204545990968344803834593280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191 : Int) * (2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640 : Int) = (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191 : Int) * 1 * 4632636261805687784570474136136015593376408233219253853107771558203512914058985374530808551983009755609791323877892415248780301787515204545990968344803834593280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2)))) = N3.frac (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191) (2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G031082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G031082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G031082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408949876273 : Int) * 1099511627776 - (817899752545 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G031082F04LogUp - q11EdgeS001G031082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817899752545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817899752545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817899752545 : Int) = (1 : Int) * 1099511627776 * (817899752545 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082F04LogUp - q11EdgeS001G031082F04LogDown) / q11EdgeS001G031082F04LogDown) = N3.frac (1) (817899752545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146705706686201001877282391179580734415110377098204845159558703223125311613086845025853934186789261241343645622439036345267780564542044904 : Int) * 2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640 - (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191 : Int) * 495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585) * (178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280 : Int) = (-52772406908559074269493411046096540979574237959248738149434057830089874779393853230648758912731485567871426261827924293546420417060576695615327275065686147613779 : Int) * 495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 * 2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) = N3.frac (-52772406908559074269493411046096540979574237959248738149434057830089874779393853230648758912731485567871426261827924293546420417060576695615327275065686147613779) (178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52772406908559074269493411046096540979574237959248738149434057830089874779393853230648758912731485567871426261827924293546420417060576695615327275065686147613779 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280) * (17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 : Int) = (65707340950380138899914718369235899250868107888212983640454741668510039448880976566892317953146253282938928928993530779860389295549192579675740818864964640880488819056837233181 : Int) * 178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) + ((q11EdgeS001G031082F04LogK : Rat) * L2.lo)) = N3.frac (65707340950380138899914718369235899250868107888212983640454741668510039448880976566892317953146253282938928928993530779860389295549192579675740818864964640880488819056837233181) (17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (35671299215903795941192650848247320068998343395788254668929840998167049438254187383887225850269175118195393193859771597415608323763867075004130456254989526368256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146705706686201001877282391179580734415110377098204845159558703223125311613086845025853934186789261241343645622439036345267780564542044904 : Int) * 2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640 + (70058774933215861487854178445038633640145370168188335663551135283559551218464280295427631443633233595928689776584055900658350050938683225742339516191 : Int) * 495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585) * (35671299215903795941192650848247320068998343395788254668929840998167049438254187383887225850269175118195393193859771597415608323763867075004130456254989526368256 : Int) = (-10554481379554004585955633675393399499807657675733270228706610827580599989145136468601051949447126065110381657610981213590495161671838157554154011660273172424073 : Int) * 495825703903063891184782286467776231761262473100009953193668625339973843644207662518913460244151447528431790126866385378273388151783175585 * 2316318130902843892285237068068007796688204116609626926553885779101756457029492687265404275991504877804895661938946207624390150893757602272995484172401917296640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) = N3.frac (-10554481379554004585955633675393399499807657675733270228706610827580599989145136468601051949447126065110381657610981213590495161671838157554154011660273172424073) (35671299215903795941192650848247320068998343395788254668929840998167049438254187383887225850269175118195393193859771597415608323763867075004130456254989526368256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35671299215903795941192650848247320068998343395788254668929840998167049438254187383887225850269175118195393193859771597415608323763867075004130456254989526368256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817899752545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10554481379554004585955633675393399499807657675733270228706610827580599989145136468601051949447126065110381657610981213590495161671838157554154011660273172424073 : Int) * 817899752545 + (1 : Int) * 35671299215903795941192650848247320068998343395788254668929840998167049438254187383887225850269175118195393193859771597415608323763867075004130456254989526368256) * (178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280 : Int) = (-52772406897551956479061512866762874095440546065884451490245463995311891081715804374114657315711653284327938839872564992111285222384261708366326141683576353700781 : Int) * 35671299215903795941192650848247320068998343395788254668929840998167049438254187383887225850269175118195393193859771597415608323763867075004130456254989526368256 * 817899752545 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) + ((q11EdgeS001G031082F04LogUp - q11EdgeS001G031082F04LogDown) / q11EdgeS001G031082F04LogDown)) = N3.frac (-52772406897551956479061512866762874095440546065884451490245463995311891081715804374114657315711653284327938839872564992111285222384261708366326141683576353700781) (178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52772406897551956479061512866762874095440546065884451490245463995311891081715804374114657315711653284327938839872564992111285222384261708366326141683576353700781 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280) * (17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 : Int) = (65707340951429859453456096119233112687220787276145923766993833173241373309063351910832968233161002610127430687327064501305567994135857555335251372520114654438220629978282096099 : Int) * 178356496079518979705963254241236600344991716978941273344649204990835247191270936919436129251345875590976965969298857987078041618819335375020652281274947631841280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) + ((q11EdgeS001G031082F04LogUp - q11EdgeS001G031082F04LogDown) / q11EdgeS001G031082F04LogDown)) + ((q11EdgeS001G031082F04LogK : Rat) * L2.hi)) = N3.frac (65707340951429859453456096119233112687220787276145923766993833173241373309063351910832968233161002610127430687327064501305567994135857555335251372520114654438220629978282096099) (17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247415039957 : Int) * 17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 ≤ (65707340950380138899914718369235899250868107888212983640454741668510039448880976566892317953146253282938928928993530779860389295549192579675740818864964640880488819056837233181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8867421382290986487887705063253200004925949871354074199502792480560903507625286799982898235838776903417885760899487270155838610115026970563405321788136023751035317125388435456 rfl
  have hInt115 : (65707340950380138899914718369235899250868107888212983640454741668510039448880976566892317953146253282938928928993530779860389295549192579675740818864964640880488819056837233181 : Int) * 1099511627776 < ((4247415039957 : Int)+1) * 17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8141979565233940623352992248266098581441820989216954828879433032023329508510018310894723343459802845782645814236588511387706313554724709335872582843950504248964682874611564543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) + ((q11EdgeS001G031082F04LogK : Rat) * L2.lo))) = N3.frac (4247415039957) 1099511627776 := root129_rdn_cert (4247415039957 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247415040026 : Int)-1) * 17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 < (65707340951429859453456096119233112687220787276145923766993833173241373309063351910832968233161002610127430687327064501305567994135857555335251372520114654438220629978282096099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6408111484799954192664812748173982377107901813068017932873555785662165052816786975271864869165735853723573844021724155420061795127780722237485779136424496445131009928749645823 rfl
  have hInt119 : (65707340951429859453456096119233112687220787276145923766993833173241373309063351910832968233161002610127430687327064501305567994135857555335251372520114654438220629978282096099 : Int) * 1099511627776 ≤ (4247415040026 : Int) * 17009400947524927111240697311519298586367770860571029028382225512584233016135305110877621579298579749200531575136075781543544923669751679899277904632086528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10601289462724972918575884563345316209259869047503011095508669726922067963318518135605756710132843895476957731114351626123483128541970957661792125495662031554868990071250354176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) + ((q11EdgeS001G031082F04LogUp - q11EdgeS001G031082F04LogDown) / q11EdgeS001G031082F04LogDown)) + ((q11EdgeS001G031082F04LogK : Rat) * L2.hi))) = N3.frac (4247415040026) 1099511627776 := root129_rup_cert (4247415040026 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082F04LogPositive.lo = N3.frac (4247415039957) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G031082F04LogPositive.hi = N3.frac (2123707520013) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247415039957 : Int) * 1099511627776 = (4247415039957 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) + ((q11EdgeS001G031082F04LogK : Rat) * L2.lo))) = q11EdgeS001G031082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247415040026 : Int) * 549755813888 = (2123707520013 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082F04LogY * q11EdgeS001G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082F04LogY) * q11EdgeS001G031082F04LogP6) / ((1 : Rat) - (q11EdgeS001G031082F04LogY ^ 2))))) + ((q11EdgeS001G031082F04LogUp - q11EdgeS001G031082F04LogDown) / q11EdgeS001G031082F04LogDown)) + ((q11EdgeS001G031082F04LogK : Rat) * L2.hi))) = q11EdgeS001G031082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082F04LogValue : QI := ⟨((4247415039957 : Rat) / 1099511627776), ((2123707520013 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082F04LogValue_exact : logI q11EdgeS001G031082F04LogArgument = q11EdgeS001G031082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082F04LogArgument q11EdgeS001G031082F04LogK q11EdgeS001G031082F04LogPositive q11EdgeS001G031082F04LogValue q11EdgeS001G031082F04LogK_exact q11EdgeS001G031082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F04LogArgument = N3.frac (1915815686302798254149149457797638414722281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (1915815686302798254149149457797638414722281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915815686302798254149149457797638414722280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F04LogPositive.lo = N3.frac (4247415039957) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G031082F04LogPositive.hi = N3.frac (2123707520013) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G031082F04LogValue.lo = N3.frac (4247415039957) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G031082F04LogValue.hi = N3.frac (2123707520013) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4247415039957 : Int) * 1099511627776 = (4247415039957 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G031082F04LogPositive.lo = q11EdgeS001G031082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2123707520013 : Int) * 549755813888 = (2123707520013 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G031082F04LogPositive.hi = q11EdgeS001G031082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082F04AtanMagnitude : Rat := ((1383901576703955572909 : Rat) / 25141843590000000000)
def q11EdgeS001G031082F04AtanReduced : Rat := ((25141843590000000000 : Rat) / 1383901576703955572909)
def q11EdgeS001G031082F04AtanRatio : Rat := ((25141843590000000000 : Rat) / 1383901576703955572909)
def q11EdgeS001G031082F04AtanDown : Rat := ((19975227889 : Rat) / 1099511627776)
def q11EdgeS001G031082F04AtanUp : Rat := ((9987613945 : Rat) / 549755813888)
def q11EdgeS001G031082F04AtanIndex : Nat := 0
theorem q11EdgeS001G031082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082F04AtanArgument = q11EdgeS001G031082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082F04AtanArgument = N3.frac (1383901576703955572909) (25141843590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (0 : Int) * 25141843590000000000 ≤ (1383901576703955572909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383901576703955572909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082F04AtanMagnitude = N3.frac (1383901576703955572909) (25141843590000000000) := rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1383901576703955572909 : Int) * 25141843590000000000 = (1383901576703955572909 : Int) * 25141843590000000000 := rfl
  have hBridge11 : q11EdgeS001G031082F04AtanArgument = q11EdgeS001G031082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082F04AtanMagnitude = q11EdgeS001G031082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G031082F04AtanMagnitude = N3.frac (1383901576703955572909) (25141843590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (1 : Int) * 25141843590000000000 < (1383901576703955572909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1358759733113955572908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25141843590000000000 * (1383901576703955572909 : Int) = (25141843590000000000 : Int) * 1 * (1383901576703955572909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082F04AtanMagnitude) = N3.frac (25141843590000000000) (1383901576703955572909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082F04AtanReduced = N3.frac (25141843590000000000) (1383901576703955572909) := rfl
  have hInt14 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25141843590000000000 : Int) * 1383901576703955572909 = (25141843590000000000 : Int) * 1383901576703955572909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082F04AtanMagnitude) = q11EdgeS001G031082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082F04AtanIndex_exact : atIdx q11EdgeS001G031082F04AtanReduced = q11EdgeS001G031082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G031082F04AtanReduced = N3.frac (25141843590000000000) (1383901576703955572909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1383901576703955572909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383901576703955572908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25141843590000000000 : Int) * 8 < (1 : Int) * 1383901576703955572909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182766827983955572908 rfl
  have hBridge13 : q11EdgeS001G031082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082F04AtanIndex]
theorem q11EdgeS001G031082F04AtanRatio_exact : (q11EdgeS001G031082F04AtanReduced - (q11EdgeS001G031082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082F04AtanReduced * ((q11EdgeS001G031082F04AtanIndex : Rat) / 4)) = q11EdgeS001G031082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G031082F04AtanReduced = N3.frac (25141843590000000000) (1383901576703955572909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25141843590000000000 : Int) * 1 - (0 : Int) * 1383901576703955572909) * (1383901576703955572909 : Int) = (25141843590000000000 : Int) * 1383901576703955572909 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082F04AtanReduced - ((q11EdgeS001G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (25141843590000000000) (1383901576703955572909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25141843590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1383901576703955572909 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082F04AtanReduced * ((q11EdgeS001G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082F04AtanReduced * ((q11EdgeS001G031082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25141843590000000000 : Int) * 1 * (1383901576703955572909 : Int) = (25141843590000000000 : Int) * 1383901576703955572909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F04AtanReduced - ((q11EdgeS001G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F04AtanReduced * ((q11EdgeS001G031082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25141843590000000000) (1383901576703955572909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082F04AtanRatio = N3.frac (25141843590000000000) (1383901576703955572909) := rfl
  have hInt35 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1383901576703955572909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25141843590000000000 : Int) * 1383901576703955572909 = (25141843590000000000 : Int) * 1383901576703955572909 := rfl
  have hBridge38 : ((q11EdgeS001G031082F04AtanReduced - ((q11EdgeS001G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F04AtanReduced * ((q11EdgeS001G031082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082F04AtanDown_exact : rdn q11EdgeS001G031082F04AtanRatio = q11EdgeS001G031082F04AtanDown := by
  have hBridge1 : q11EdgeS001G031082F04AtanRatio = N3.frac (25141843590000000000) (1383901576703955572909) := rfl
  have hInt2 : 0 < (1383901576703955572909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19975227889 : Int) * 1383901576703955572909 ≤ (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322565499251170340899 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 < ((19975227889 : Int)+1) * 1383901576703955572909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061336077452785232009 rfl
  have hBridge5 : (rdn q11EdgeS001G031082F04AtanRatio) = N3.frac (19975227889) 1099511627776 := root129_rdn_cert (19975227889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19975227889 : Int) * 1099511627776 = (19975227889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082F04AtanRatio) = q11EdgeS001G031082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082F04AtanUp_exact : rup q11EdgeS001G031082F04AtanRatio = q11EdgeS001G031082F04AtanUp := by
  have hBridge1 : q11EdgeS001G031082F04AtanRatio = N3.frac (25141843590000000000) (1383901576703955572909) := rfl
  have hInt2 : 0 < (1383901576703955572909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19975227890 : Int)-1) * 1383901576703955572909 < (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322565499251170340898 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 ≤ (19975227890 : Int) * 1383901576703955572909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1061336077452785232010 rfl
  have hBridge5 : (rup q11EdgeS001G031082F04AtanRatio) = N3.frac (19975227890) 1099511627776 := root129_rup_cert (19975227890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F04AtanUp = N3.frac (9987613945) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19975227890 : Int) * 549755813888 = (9987613945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082F04AtanRatio) = q11EdgeS001G031082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082F04AtanH0 : Rat := ((8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G031082F04AtanH1 : Rat := ((2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G031082F04AtanH2 : Rat := ((1224136429053551779968344048418476168405096344129978037645989995801823390693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G031082F04AtanH3 : Rat := ((144651529392289030328285413333882210640290623718015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G031082F04AtanH4 : Rat := ((13294592928197963571201047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G031082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F04AtanP1 : Rat := ((399009729217483396321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G031082F04AtanP2 : Rat := ((159208764010209423103382641693317156335041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G031082F04AtanP3 : Rat := ((63525845816763877866735984100356320479394976262251437662784161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G031082F04AtanP4 : Rat := ((25347430537658555266989421526199666290690287846499925408427518115069682639044471681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G031082F04AtanP5 : Rat := ((10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G031082F04AtanP6 : Rat := ((4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G031082F04AtanH6_exact : hsum (-q11EdgeS001G031082F04AtanDown ^ 2) 6 0 = q11EdgeS001G031082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge8 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (-399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082F04AtanH5_exact : hsum (-q11EdgeS001G031082F04AtanDown ^ 2) 5 1 = q11EdgeS001G031082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge8 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (-399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-399009729217483396321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH6)) = q11EdgeS001G031082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F04AtanDown ^ 2) 5 0 q11EdgeS001G031082F04AtanH6 q11EdgeS001G031082F04AtanH5 q11EdgeS001G031082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bbd5cb58d53aa29f : q11EdgeS001G031082F04AtanH4 = N3.frac (13294592928197963571201047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanH4_exact : hsum (-q11EdgeS001G031082F04AtanDown ^ 2) 4 2 = q11EdgeS001G031082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge8 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (-399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F04AtanH4 = N3.frac (13294592928197963571201047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbd5cb58d53aa29f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-399009729217483396321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-399009729217483396321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH5) = N3.frac (-399009729217483396321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-399009729217483396321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294592928197963571201047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH5)) = N3.frac (13294592928197963571201047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294592928197963571201047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294592928197963571201047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH5)) = q11EdgeS001G031082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F04AtanDown ^ 2) 4 1 q11EdgeS001G031082F04AtanH5 q11EdgeS001G031082F04AtanH4 q11EdgeS001G031082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_27552545e8f73577 : q11EdgeS001G031082F04AtanH3 = N3.frac (144651529392289030328285413333882210640290623718015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanH3_exact : hsum (-q11EdgeS001G031082F04AtanDown ^ 2) 3 3 = q11EdgeS001G031082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge8 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (-399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F04AtanH3 = N3.frac (144651529392289030328285413333882210640290623718015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27552545e8f73577
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F04AtanH4 = N3.frac (13294592928197963571201047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbd5cb58d53aa29f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-399009729217483396321 : Int) * (13294592928197963571201047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5304671924336939125626443575686900806671148087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH4) = N3.frac (-5304671924336939125626443575686900806671148087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5304671924336939125626443575686900806671148087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144651529392289030328285413333882210640290623718015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH4)) = N3.frac (144651529392289030328285413333882210640290623718015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144651529392289030328285413333882210640290623718015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144651529392289030328285413333882210640290623718015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH4)) = q11EdgeS001G031082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F04AtanDown ^ 2) 3 2 q11EdgeS001G031082F04AtanH4 q11EdgeS001G031082F04AtanH3 q11EdgeS001G031082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac9f24de55a39fd4 : q11EdgeS001G031082F04AtanH2 = N3.frac (1224136429053551779968344048418476168405096344129978037645989995801823390693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanH2_exact : hsum (-q11EdgeS001G031082F04AtanDown ^ 2) 2 4 = q11EdgeS001G031082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge8 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (-399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F04AtanH2 = N3.frac (1224136429053551779968344048418476168405096344129978037645989995801823390693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac9f24de55a39fd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F04AtanH3 = N3.frac (144651529392289030328285413333882210640290623718015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27552545e8f73577
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-399009729217483396321 : Int) * (144651529392289030328285413333882210640290623718015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-57717367573712086576223919273272612669999280965180066456620338792422815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH3) = N3.frac (-57717367573712086576223919273272612669999280965180066456620338792422815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-57717367573712086576223919273272612669999280965180066456620338792422815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224136429053551779968344048418476168405096344129978037645989995801823390693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH3)) = N3.frac (1224136429053551779968344048418476168405096344129978037645989995801823390693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224136429053551779968344048418476168405096344129978037645989995801823390693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224136429053551779968344048418476168405096344129978037645989995801823390693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH3)) = q11EdgeS001G031082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F04AtanDown ^ 2) 2 3 q11EdgeS001G031082F04AtanH3 q11EdgeS001G031082F04AtanH2 q11EdgeS001G031082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a14c8249eccce52 : q11EdgeS001G031082F04AtanH1 = N3.frac (2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanH1_exact : hsum (-q11EdgeS001G031082F04AtanDown ^ 2) 1 5 = q11EdgeS001G031082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge8 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (-399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F04AtanH1 = N3.frac (2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9a14c8249eccce52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F04AtanH2 = N3.frac (1224136429053551779968344048418476168405096344129978037645989995801823390693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac9f24de55a39fd4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-399009729217483396321 : Int) * (1224136429053551779968344048418476168405096344129978037645989995801823390693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-488442345081914770363463888033769412064552920282332384263686481659985388979644134849533741840453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH2) = N3.frac (-488442345081914770363463888033769412064552920282332384263686481659985388979644134849533741840453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-488442345081914770363463888033769412064552920282332384263686481659985388979644134849533741840453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH2)) = N3.frac (2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH2)) = q11EdgeS001G031082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F04AtanDown ^ 2) 1 4 q11EdgeS001G031082F04AtanH2 q11EdgeS001G031082F04AtanH1 q11EdgeS001G031082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ac684c06d8992bca : q11EdgeS001G031082F04AtanH0 = N3.frac (8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanH0_exact : hsum (-q11EdgeS001G031082F04AtanDown ^ 2) 0 6 = q11EdgeS001G031082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge8 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (-399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F04AtanH0 = N3.frac (8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac684c06d8992bca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F04AtanH1 = N3.frac (2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9a14c8249eccce52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-399009729217483396321 : Int) * (2466576584143569230395886606737798922954059170401651616904569370553003797887660191141671676669904827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-984188054933310708518395548966868288925723621123952427445650914758281549182942497224546800300473142192723363983791941467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH1) = N3.frac (-984188054933310708518395548966868288925723621123952427445650914758281549182942497224546800300473142192723363983791941467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-984188054933310708518395548966868288925723621123952427445650914758281549182942497224546800300473142192723363983791941467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH1)) = N3.frac (8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F04AtanDown ^ 2)) * q11EdgeS001G031082F04AtanH1)) = q11EdgeS001G031082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F04AtanDown ^ 2) 0 5 q11EdgeS001G031082F04AtanH1 q11EdgeS001G031082F04AtanH0 q11EdgeS001G031082F04AtanH1_exact hBridge33
theorem q11EdgeS001G031082F04AtanP0_exact : (q11EdgeS001G031082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ab0f484ebafa829 : q11EdgeS001G031082F04AtanP1 = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanP1_exact : (q11EdgeS001G031082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G031082F04AtanP1 = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ab0f484ebafa829
  have hBridge2 : q11EdgeS001G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge10 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (399009729217483396321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F04AtanP0 * (q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (399009729217483396321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (399009729217483396321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F04AtanP0 * (q11EdgeS001G031082F04AtanDown ^ 2)) = q11EdgeS001G031082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04AtanDown ^ 2) 0 q11EdgeS001G031082F04AtanP0 q11EdgeS001G031082F04AtanP1 q11EdgeS001G031082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb1b6bd1c5d351eb : q11EdgeS001G031082F04AtanP2 = N3.frac (159208764010209423103382641693317156335041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanP2_exact : (q11EdgeS001G031082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G031082F04AtanP2 = N3.frac (159208764010209423103382641693317156335041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb1b6bd1c5d351eb
  have hBridge2 : q11EdgeS001G031082F04AtanP1 = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ab0f484ebafa829
  have hBridge3 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge10 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (399009729217483396321 : Int) * (399009729217483396321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (159208764010209423103382641693317156335041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F04AtanP1 * (q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (159208764010209423103382641693317156335041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159208764010209423103382641693317156335041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (159208764010209423103382641693317156335041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F04AtanP1 * (q11EdgeS001G031082F04AtanDown ^ 2)) = q11EdgeS001G031082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04AtanDown ^ 2) 1 q11EdgeS001G031082F04AtanP1 q11EdgeS001G031082F04AtanP2 q11EdgeS001G031082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_37455958c67ab3f7 : q11EdgeS001G031082F04AtanP3 = N3.frac (63525845816763877866735984100356320479394976262251437662784161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanP3_exact : (q11EdgeS001G031082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G031082F04AtanP3 = N3.frac (63525845816763877866735984100356320479394976262251437662784161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37455958c67ab3f7
  have hBridge2 : q11EdgeS001G031082F04AtanP2 = N3.frac (159208764010209423103382641693317156335041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb1b6bd1c5d351eb
  have hBridge3 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge10 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159208764010209423103382641693317156335041 : Int) * (399009729217483396321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (63525845816763877866735984100356320479394976262251437662784161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F04AtanP2 * (q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (63525845816763877866735984100356320479394976262251437662784161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63525845816763877866735984100356320479394976262251437662784161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (63525845816763877866735984100356320479394976262251437662784161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F04AtanP2 * (q11EdgeS001G031082F04AtanDown ^ 2)) = q11EdgeS001G031082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04AtanDown ^ 2) 2 q11EdgeS001G031082F04AtanP2 q11EdgeS001G031082F04AtanP3 q11EdgeS001G031082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_02f8171f4aaa2beb : q11EdgeS001G031082F04AtanP4 = N3.frac (25347430537658555266989421526199666290690287846499925408427518115069682639044471681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanP4_exact : (q11EdgeS001G031082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G031082F04AtanP4 = N3.frac (25347430537658555266989421526199666290690287846499925408427518115069682639044471681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02f8171f4aaa2beb
  have hBridge2 : q11EdgeS001G031082F04AtanP3 = N3.frac (63525845816763877866735984100356320479394976262251437662784161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37455958c67ab3f7
  have hBridge3 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge10 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63525845816763877866735984100356320479394976262251437662784161 : Int) * (399009729217483396321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25347430537658555266989421526199666290690287846499925408427518115069682639044471681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F04AtanP3 * (q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (25347430537658555266989421526199666290690287846499925408427518115069682639044471681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25347430537658555266989421526199666290690287846499925408427518115069682639044471681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25347430537658555266989421526199666290690287846499925408427518115069682639044471681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F04AtanP3 * (q11EdgeS001G031082F04AtanDown ^ 2)) = q11EdgeS001G031082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04AtanDown ^ 2) 3 q11EdgeS001G031082F04AtanP3 q11EdgeS001G031082F04AtanP4 q11EdgeS001G031082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6097755b4720ab91 : q11EdgeS001G031082F04AtanP5 = N3.frac (10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanP5_exact : (q11EdgeS001G031082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G031082F04AtanP5 = N3.frac (10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6097755b4720ab91
  have hBridge2 : q11EdgeS001G031082F04AtanP4 = N3.frac (25347430537658555266989421526199666290690287846499925408427518115069682639044471681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02f8171f4aaa2beb
  have hBridge3 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge10 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25347430537658555266989421526199666290690287846499925408427518115069682639044471681 : Int) * (399009729217483396321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F04AtanP4 * (q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F04AtanP4 * (q11EdgeS001G031082F04AtanDown ^ 2)) = q11EdgeS001G031082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04AtanDown ^ 2) 4 q11EdgeS001G031082F04AtanP4 q11EdgeS001G031082F04AtanP5 q11EdgeS001G031082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_607acde9bb841a7a : q11EdgeS001G031082F04AtanP6 = N3.frac (4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanP6_exact : (q11EdgeS001G031082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G031082F04AtanP6 = N3.frac (4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_607acde9bb841a7a
  have hBridge2 : q11EdgeS001G031082F04AtanP5 = N3.frac (10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6097755b4720ab91
  have hBridge3 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19975227889 : Int) * (19975227889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399009729217483396321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F04AtanDown ^ 2) = (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanDown) := pow_two q11EdgeS001G031082F04AtanDown
  have hBridge10 : (q11EdgeS001G031082F04AtanDown ^ 2) = N3.frac (399009729217483396321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10113871395190109712953585419542637576835777685440068700122791209534524601543246136302986472342984085601 : Int) * (399009729217483396321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F04AtanP5 * (q11EdgeS001G031082F04AtanDown ^ 2)) = N3.frac (4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F04AtanP5 * (q11EdgeS001G031082F04AtanDown ^ 2)) = q11EdgeS001G031082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F04AtanDown ^ 2) 5 q11EdgeS001G031082F04AtanP5 q11EdgeS001G031082F04AtanP6 q11EdgeS001G031082F04AtanP5_exact hBridge19
def q11EdgeS001G031082F04AtanSeries : QI := ⟨((2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Rat) / (45045 * 2 ^ 520)), ((2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G031082F04AtanShifted : QI := ⟨((2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Rat) / (45045 * 2 ^ 520)), ((2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G031082F04AtanPositive : QI := ⟨((4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G031082F04AtanValue : QI := ⟨((853567897741 : Rat) / 549755813888), ((426783948871 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6b4862f7a37df58e : q11EdgeS001G031082F04AtanSeries.lo = N3.frac (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7832724d685067dd : q11EdgeS001G031082F04AtanSeries.hi = N3.frac (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanSeries_exact : atser q11EdgeS001G031082F04AtanRatio = q11EdgeS001G031082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082F04AtanRatio q11EdgeS001G031082F04AtanDown q11EdgeS001G031082F04AtanUp q11EdgeS001G031082F04AtanH0 q11EdgeS001G031082F04AtanP6 q11EdgeS001G031082F04AtanSeries
    q11EdgeS001G031082F04AtanDown_exact q11EdgeS001G031082F04AtanUp_exact q11EdgeS001G031082F04AtanH0_exact q11EdgeS001G031082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F04AtanDown = N3.frac (19975227889) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082F04AtanUp = N3.frac (9987613945) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G031082F04AtanH0 = N3.frac (8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac684c06d8992bca
  have hBridge7 : q11EdgeS001G031082F04AtanP6 = N3.frac (4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_607acde9bb841a7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19975227889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19975227889 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19975227889 : Int) * (8946511639516204952449241535441469276263504848532135519530789019498585728739171796894496602315377112783211767521586272606373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (178708608810927211633604008375647619014355407763285834142458921016463114444768093284089192121185862876819510109590174522086378668736597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanH0) = N3.frac (178708608810927211633604008375647619014355407763285834142458921016463114444768093284089192121185862876819510109590174522086378668736597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19975227889 : Int) * (4035533086735256681025633751671815288754778838452331585272187719642225179393535590476306101902674467747438725461558072473921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (80610693061136355214396816440294545131191046335880039479204585793440689505439780233196392440427178991836869037158329206674149984382769 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanP6) = N3.frac (80610693061136355214396816440294545131191046335880039479204585793440689505439780233196392440427178991836869037158329206674149984382769) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (80610693061136355214396816440294545131191046335880039479204585793440689505439780233196392440427178991836869037158329206674149984382769 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (80610693061136355214396816440294545131191046335880039479204585793440689505439780233196392440427178991836869037158329206674149984382769 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanP6) / (13 : Rat)) = N3.frac (80610693061136355214396816440294545131191046335880039479204585793440689505439780233196392440427178991836869037158329206674149984382769) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((178708608810927211633604008375647619014355407763285834142458921016463114444768093284089192121185862876819510109590174522086378668736597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (80610693061136355214396816440294545131191046335880039479204585793440689505439780233196392440427178991836869037158329206674149984382769 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanH0) - ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanP6) / (13 : Rat))) = N3.frac (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((178708608810927211633604008375647619014355407763285834142458921016463114444768093284089192121185862876819510109590174522086378668736597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (80610693061136355214396816440294545131191046335880039479204585793440689505439780233196392440427178991836869037158329206674149984382769 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2808590867926224162858850597115178624487711664215023116305712710471292212952056871315644108630867040726895090132958172457625817332503224410808027075605856894521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanH0) + ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanP6) / (13 : Rat))) = N3.frac (2808590867926224162858850597115178624487711664215023116305712710471292212952056871315644108630867040726895090132958172457625817332503224410808027075605856894521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9987613945 : Int) * 1099511627776 - (19975227889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G031082F04AtanUp - q11EdgeS001G031082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2808590867926224162858850597115178624487711664215023116305712710471292212952056871315644108630867040726895090132958172457625817332503224410808027075605856894521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanH0) + ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F04AtanUp - q11EdgeS001G031082F04AtanDown)) = N3.frac (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082F04AtanSeries.lo = N3.frac (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b4862f7a37df58e
  have hBridge52 : q11EdgeS001G031082F04AtanSeries.hi = N3.frac (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7832724d685067dd
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanH0) - ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanP6) / (13 : Rat))) = q11EdgeS001G031082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanH0) + ((q11EdgeS001G031082F04AtanDown * q11EdgeS001G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F04AtanUp - q11EdgeS001G031082F04AtanDown)) = q11EdgeS001G031082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e94e591f88812d0 : q11EdgeS001G031082F04AtanShifted.lo = N3.frac (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cebcebd07c9a4bf4 : q11EdgeS001G031082F04AtanShifted.hi = N3.frac (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanShifted_exact : atanS q11EdgeS001G031082F04AtanReduced = q11EdgeS001G031082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082F04AtanReduced q11EdgeS001G031082F04AtanRatio q11EdgeS001G031082F04AtanIndex q11EdgeS001G031082F04AtanSeries q11EdgeS001G031082F04AtanShifted
    q11EdgeS001G031082F04AtanIndex_exact q11EdgeS001G031082F04AtanRatio_exact q11EdgeS001G031082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F04AtanSeries.lo = N3.frac (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b4862f7a37df58e
  have hBridge5 : q11EdgeS001G031082F04AtanSeries.hi = N3.frac (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7832724d685067dd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082F04AtanSeries.lo) = N3.frac (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082F04AtanSeries.hi) = N3.frac (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082F04AtanShifted.lo = N3.frac (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e94e591f88812d0
  have hBridge17 : q11EdgeS001G031082F04AtanShifted.hi = N3.frac (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cebcebd07c9a4bf4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082F04AtanSeries.lo) = q11EdgeS001G031082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082F04AtanSeries.hi) = q11EdgeS001G031082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ec62ee8d130ff745 : q11EdgeS001G031082F04AtanPositive.lo = N3.frac (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae6e30b412487778 : q11EdgeS001G031082F04AtanPositive.hi = N3.frac (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F04AtanPositive_exact : atanP q11EdgeS001G031082F04AtanMagnitude = q11EdgeS001G031082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082F04AtanMagnitude q11EdgeS001G031082F04AtanReduced q11EdgeS001G031082F04AtanShifted q11EdgeS001G031082F04AtanPositive
    q11EdgeS001G031082F04AtanReduced_exact q11EdgeS001G031082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F04AtanMagnitude = N3.frac (1383901576703955572909) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (1 : Int) * 25141843590000000000 < (1383901576703955572909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1358759733113955572908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082F04AtanShifted.lo = N3.frac (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e94e591f88812d0
  have hBridge24 : q11EdgeS001G031082F04AtanShifted.hi = N3.frac (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cebcebd07c9a4bf4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2808590868066843326307834467177762671703744840457468719642056335961742938198381741290780450989186229139390085973852576569989578660828678475281567887227697872441 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F04AtanShifted.hi) = N3.frac (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2808590867926224162858291965012264949546075894277091875107953556520184564278465983536095564652594343049879039133346012107212387830075717189405775216214084305351 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F04AtanShifted.lo) = N3.frac (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082F04AtanPositive.lo = N3.frac (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec62ee8d130ff745
  have hBridge46 : q11EdgeS001G031082F04AtanPositive.hi = N3.frac (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae6e30b412487778
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F04AtanShifted.hi) = q11EdgeS001G031082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F04AtanShifted.lo) = q11EdgeS001G031082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082F04AtanValue_exact : atanI q11EdgeS001G031082F04AtanArgument = q11EdgeS001G031082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082F04AtanArgument q11EdgeS001G031082F04AtanMagnitude q11EdgeS001G031082F04AtanPositive q11EdgeS001G031082F04AtanValue
    q11EdgeS001G031082F04AtanMagnitude_exact q11EdgeS001G031082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F04AtanArgument = N3.frac (1383901576703955572909) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (0 : Int) * 25141843590000000000 ≤ (1383901576703955572909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383901576703955572909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F04AtanPositive.lo = N3.frac (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec62ee8d130ff745
  have hBridge10 : q11EdgeS001G031082F04AtanPositive.hi = N3.frac (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae6e30b412487778
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707135795482 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1271696578297011550757040116269493001492075927145699567946522908914836282578113347140517204244483030991003820334566946516731780587165513542317974688522450880112748749737951232 rfl
  have hInt13 : (4578704976168729724161634846728288991013119212771556272582918855166796095132167729560211857817924205123625684909847173436603842156185374036039559939866137291518162382708499307 : Int) * 1099511627776 < ((1707135795482 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1677301020356622659937842481602491074739896892134497500898974284602970654602857959353820821931924024186229993395951921455472045835022637059425695816746387519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G031082F04AtanPositive.lo) = N3.frac (1707135795482) 1099511627776 := root129_rdn_cert (1707135795482 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707135795484 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1271696594521012665091798793677562949758003937172170155728042764267903838928689133859516338513673701294371326191924185154436194496940574014168979737063974585878453218101428223 rfl
  have hInt17 : (4578704976171411821867907058349896886076253754281507487148460257262189206443800835296986624131037616612333471362607767147220105959616429093786088423154553278884523862676249749 : Int) * 1099511627776 ≤ (1707135795484 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1677301004132621545603083804194421126473968882108026913117454429249903098252282172634821687662733353882862487538594682817767631925247576587574690768204863814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G031082F04AtanPositive.hi) = N3.frac (1707135795484) 1099511627776 := root129_rup_cert (1707135795484 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082F04AtanValue.lo = N3.frac (853567897741) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G031082F04AtanValue.hi = N3.frac (426783948871) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707135795482 : Int) * 549755813888 = (853567897741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082F04AtanPositive.lo) = q11EdgeS001G031082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707135795484 : Int) * 274877906944 = (426783948871 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082F04AtanPositive.hi) = q11EdgeS001G031082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082F04 : EV := ⟨⟨((7279597588425 : Rat) / 1099511627776), ((909949698583 : Rat) / 137438953472)⟩, ⟨((4247415039957 : Rat) / 2199023255552), ((2123707520013 : Rat) / 1099511627776)⟩, ⟨((853567897741 : Rat) / 549755813888), ((426783948871 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G031082F04AtU_exact : edge q11EdgeS001G031082F04U q11EdgeS001G031082Y = q11EdgeS001G031082F04 := by
  refine q11Edge082_exact q11EdgeS001G031082F04U q11EdgeS001G031082Y q11EdgeS001G031082F04LogArgument q11EdgeS001G031082F04AtanArgument q11EdgeS001G031082F04LogValue q11EdgeS001G031082F04AtanValue q11EdgeS001G031082F04
    q11EdgeS001G031082F04LogArgument_exact q11EdgeS001G031082F04AtanArgument_exact q11EdgeS001G031082F04LogValue_exact q11EdgeS001G031082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F04U = N3.frac (1383901576703955572909) (200602689021094205000) := rfl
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
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (1383901576703955572909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383901576703955572909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082F04LogValue.lo = N3.frac (4247415039957) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G031082F04LogValue.hi = N3.frac (2123707520013) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4247415039957 : Int) * (2199023255552 : Int) = (4247415039957 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.lo) = N3.frac (4247415039957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2123707520013 : Int) * (1099511627776 : Int) = (2123707520013 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.hi) = N3.frac (2123707520013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082F04AtanValue.lo = N3.frac (853567897741) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G031082F04AtanValue.hi = N3.frac (426783948871) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4247415039957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048391784405 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.lo) - (1 : Rat)) = N3.frac (2048391784405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88225995656730405336076255232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1383901576703955572909 : Int) * (2048391784405 : Int) * (88225995656730405336076255232000 : Int) = (566954524029101706882582117336829 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.lo) - (1 : Rat))) = N3.frac (566954524029101706882582117336829) (88225995656730405336076255232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (853567897741 : Int) * (172316397767051572922023936 : Int) = (33531672778827088015921875 : Int) * 40120537804218841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082F04AtanValue.lo) = N3.frac (33531672778827088015921875) (172316397767051572922023936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88225995656730405336076255232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88225995656730405336076255232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((566954524029101706882582117336829 : Int) * 172316397767051572922023936 + (33531672778827088015921875 : Int) * 88225995656730405336076255232000) * (88225995656730405336076255232000 : Int) = (584122740491861175946734117336829 : Int) * 88225995656730405336076255232000 * 172316397767051572922023936 := rfl
  have hBridge57 : ((q11EdgeS001G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F04AtanValue.lo)) = N3.frac (584122740491861175946734117336829) (88225995656730405336076255232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2123707520013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024195892237 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024195892237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1383901576703955572909 : Int) * (1024195892237 : Int) * (220564989141826013340190638080000 : Int) = (1417386310120498871602741760607433 : Int) * 200602689021094205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.hi) - (1 : Rat))) = N3.frac (1417386310120498871602741760607433) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86158198883525786461011968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (426783948871 : Int) * (86158198883525786461011968 : Int) = (16765836389433186073265625 : Int) * 40120537804218841 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082F04AtanValue.hi) = N3.frac (16765836389433186073265625) (86158198883525786461011968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86158198883525786461011968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1417386310120498871602741760607433 : Int) * 86158198883525786461011968 + (16765836389433186073265625 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (1460306851277447827950301760607433 : Int) * 220564989141826013340190638080000 * 86158198883525786461011968 := rfl
  have hBridge77 : ((q11EdgeS001G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F04AtanValue.hi)) = N3.frac (1460306851277447827950301760607433) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88225995656730405336076255232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7279597588425 : Int) * 88225995656730405336076255232000 ≤ (584122740491861175946734117336829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55125640137707985319446974562304 rfl
  have hInt80 : (584122740491861175946734117336829 : Int) * 1099511627776 < ((7279597588425 : Int)+1) * 88225995656730405336076255232000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33100355519022420016629280669695 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F04AtanValue.lo))) = N3.frac (7279597588425) 1099511627776 := root129_rdn_cert (7279597588425 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7279597588664 : Int)-1) * 220564989141826013340190638080000 < (1460306851277447827950301760607433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194381880613639163981988267819007 rfl
  have hInt84 : (1460306851277447827950301760607433 : Int) * 1099511627776 ≤ (7279597588664 : Int) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26183108528186849358202370260992 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F04AtanValue.hi))) = N3.frac (7279597588664) 1099511627776 := root129_rup_cert (7279597588664 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082F04.g.lo = N3.frac (7279597588425) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7279597588425 : Int) * 1099511627776 = (7279597588425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F04AtanValue.lo))) = q11EdgeS001G031082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082F04.g.hi = N3.frac (909949698583) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7279597588664 : Int) * 137438953472 = (909949698583 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F04AtanValue.hi))) = q11EdgeS001G031082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082F04.l.lo = N3.frac (4247415039957) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4247415039957 : Int) * 2199023255552 = (4247415039957 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.lo) = q11EdgeS001G031082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082F04.l.hi = N3.frac (2123707520013) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2123707520013 : Int) * 1099511627776 = (2123707520013 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F04LogValue.hi) = q11EdgeS001G031082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082F04.a.lo = N3.frac (853567897741) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853567897741 : Int) * 549755813888 = (853567897741 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G031082F04AtanValue.lo = q11EdgeS001G031082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082F04.a.hi = N3.frac (426783948871) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426783948871 : Int) * 274877906944 = (426783948871 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G031082F04AtanValue.hi = q11EdgeS001G031082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082F04_exact : edge (q11EdgeS001G031082X + frequencyEdge 4) q11EdgeS001G031082Y = q11EdgeS001G031082F04 := by
  rw [q11EdgeS001G031082F04U_exact]
  exact q11EdgeS001G031082F04AtU_exact

end Li2Lean.P0.Q11Data
end
