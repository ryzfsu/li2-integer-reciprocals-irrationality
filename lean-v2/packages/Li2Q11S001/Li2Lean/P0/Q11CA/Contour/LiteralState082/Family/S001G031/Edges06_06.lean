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
def q11EdgeS001G031082P06U : Rat := ((280586787087937445409 : Rat) / 200602689021094205000)
def q11EdgeS001G031082P06LogArgument : Rat := ((79361057387435563624431416071060855177281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082P06AtanArgument : Rat := ((93528929029312481803 : Rat) / 8380614530000000000)
theorem q11EdgeS001G031082P06U_exact : q11EdgeS001G031082X - pinnedEdge 6 = q11EdgeS001G031082P06U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (32 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (280586787087937445409 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 6) = N3.frac (280586787087937445409) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P06U = N3.frac (280586787087937445409) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (280586787087937445409 : Int) * 200602689021094205000 = (280586787087937445409 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 6) = q11EdgeS001G031082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P06LogArgument_exact : q11EdgeS001G031082P06U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P06LogArgument := by
  have hBridge1 : q11EdgeS001G031082P06U = N3.frac (280586787087937445409) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280586787087937445409 : Int) * (280586787087937445409 : Int) * (40241438842493829491079455484582025000000 : Int) = (78728945088331539536331416071060855177281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082P06U * q11EdgeS001G031082P06U) = N3.frac (78728945088331539536331416071060855177281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06U ^ 2) = (q11EdgeS001G031082P06U * q11EdgeS001G031082P06U) := pow_two q11EdgeS001G031082P06U
  have hBridge8 : (q11EdgeS001G031082P06U ^ 2) = N3.frac (78728945088331539536331416071060855177281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78728945088331539536331416071060855177281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (79361057387435563624431416071060855177281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P06U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (79361057387435563624431416071060855177281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P06LogArgument = N3.frac (79361057387435563624431416071060855177281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79361057387435563624431416071060855177281 : Int) * 40241438842493829491079455484582025000000 = (79361057387435563624431416071060855177281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082P06U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P06AtanArgument_exact : q11EdgeS001G031082P06U / q11EdgeS001G031082Y = q11EdgeS001G031082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P06U = N3.frac (280586787087937445409) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (280586787087937445409 : Int) * 40120537804218841 * (8380614530000000000 : Int) = (93528929029312481803 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P06U / q11EdgeS001G031082Y) = N3.frac (93528929029312481803) (8380614530000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P06AtanArgument = N3.frac (93528929029312481803) (8380614530000000000) := rfl
  have hInt10 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93528929029312481803 : Int) * 8380614530000000000 = (93528929029312481803 : Int) * 8380614530000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P06U / q11EdgeS001G031082Y) = q11EdgeS001G031082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P06LogK : Int := 1
def q11EdgeS001G031082P06LogDown : Rat := ((1084185952341 : Rat) / 1099511627776)
def q11EdgeS001G031082P06LogUp : Rat := ((542092976171 : Rat) / 549755813888)
def q11EdgeS001G031082P06LogY : Rat := ((-15325675435 : Rat) / 2183697580117)
theorem q11EdgeS001G031082P06LogK_exact : logRed q11EdgeS001G031082P06LogArgument = q11EdgeS001G031082P06LogK := by
  have hBridge1 : q11EdgeS001G031082P06LogArgument = N3.frac (79361057387435563624431416071060855177281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10373260216938302595495707585917245429121 : Int) * 79361057387435563624431416071060855177281 + (-20457342556596959701553491448099729816615 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P06LogArgument.num = (79361057387435563624431416071060855177281 : Int) ∧ q11EdgeS001G031082P06LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (10373260216938302595495707585917245429121) (-20457342556596959701553491448099729816615) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79361057387435563624431416071060855177281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79361057387435563624431416071060855177281 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79361057387435563624431416071060855177281 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80482877684987658982158910969164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79361057387435563624431416071060855177281 : Int) * 1 * (80482877684987658982158910969164050000000 : Int) = (79361057387435563624431416071060855177281 : Int) * 40241438842493829491079455484582025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P06LogArgument / pow2z (1 : Int)) = N3.frac (79361057387435563624431416071060855177281) (80482877684987658982158910969164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80482877684987658982158910969164050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80482877684987658982158910969164049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (79361057387435563624431416071060855177281 : Int) * 3 ≤ (4 : Int) * 80482877684987658982158910969164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83848338577643945055341395663473634468157 rfl
  have hBridge42 : (q11EdgeS001G031082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80482877684987658982158910969164050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80482877684987658982158910969164049999999 rfl
  have hInt45 : (2 : Int) * 80482877684987658982158910969164050000000 ≤ (79361057387435563624431416071060855177281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77117416792331372908976426274854465531843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79361057387435563624431416071060855177281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G031082P06LogDown_exact : rdn (q11EdgeS001G031082P06LogArgument / pow2z q11EdgeS001G031082P06LogK) = q11EdgeS001G031082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogArgument = N3.frac (79361057387435563624431416071060855177281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80482877684987658982158910969164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79361057387435563624431416071060855177281 : Int) * 1 * (80482877684987658982158910969164050000000 : Int) = (79361057387435563624431416071060855177281 : Int) * 40241438842493829491079455484582025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P06LogArgument / pow2z q11EdgeS001G031082P06LogK) = N3.frac (79361057387435563624431416071060855177281) (80482877684987658982158910969164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80482877684987658982158910969164050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084185952341 : Int) * 80482877684987658982158910969164050000000 ≤ (79361057387435563624431416071060855177281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41263998606498989462290529216288313757056 rfl
  have hInt18 : (79361057387435563624431416071060855177281 : Int) * 1099511627776 < ((1084185952341 : Int)+1) * 80482877684987658982158910969164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39218879078488669519868381752875736242943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P06LogArgument / pow2z q11EdgeS001G031082P06LogK)) = N3.frac (1084185952341) 1099511627776 := root129_rdn_cert (1084185952341 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P06LogDown = N3.frac (1084185952341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084185952341 : Int) * 1099511627776 = (1084185952341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P06LogArgument / pow2z q11EdgeS001G031082P06LogK)) = q11EdgeS001G031082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P06LogUp_exact : rup (q11EdgeS001G031082P06LogArgument / pow2z q11EdgeS001G031082P06LogK) = q11EdgeS001G031082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogArgument = N3.frac (79361057387435563624431416071060855177281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80482877684987658982158910969164050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79361057387435563624431416071060855177281 : Int) * 1 * (80482877684987658982158910969164050000000 : Int) = (79361057387435563624431416071060855177281 : Int) * 40241438842493829491079455484582025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P06LogArgument / pow2z q11EdgeS001G031082P06LogK) = N3.frac (79361057387435563624431416071060855177281) (80482877684987658982158910969164050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80482877684987658982158910969164050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084185952342 : Int)-1) * 80482877684987658982158910969164050000000 < (79361057387435563624431416071060855177281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41263998606498989462290529216288313757055 rfl
  have hInt18 : (79361057387435563624431416071060855177281 : Int) * 1099511627776 ≤ (1084185952342 : Int) * 80482877684987658982158910969164050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39218879078488669519868381752875736242944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P06LogArgument / pow2z q11EdgeS001G031082P06LogK)) = N3.frac (1084185952342) 1099511627776 := root129_rup_cert (1084185952342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P06LogUp = N3.frac (542092976171) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084185952342 : Int) * 549755813888 = (542092976171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P06LogArgument / pow2z q11EdgeS001G031082P06LogK)) = q11EdgeS001G031082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P06LogY_exact : logCoordinate q11EdgeS001G031082P06LogDown = q11EdgeS001G031082P06LogY := by
  have hBridge1 : q11EdgeS001G031082P06LogDown = N3.frac (1084185952341) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1084185952341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15325675435 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P06LogDown - (1 : Rat)) = N3.frac (-15325675435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1084185952341 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183697580117 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P06LogDown + (1 : Rat)) = N3.frac (2183697580117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15325675435 : Int) * 1099511627776 * (2183697580117 : Int) = (-15325675435 : Int) * 1099511627776 * (2183697580117 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P06LogDown - (1 : Rat)) / (q11EdgeS001G031082P06LogDown + (1 : Rat))) = N3.frac (-15325675435) (2183697580117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P06LogDown = ((q11EdgeS001G031082P06LogDown - (1 : Rat)) / (q11EdgeS001G031082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P06LogDown = N3.frac (-15325675435) (2183697580117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt23 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15325675435 : Int) * 2183697580117 = (-15325675435 : Int) * 2183697580117 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P06LogDown = q11EdgeS001G031082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P06LogH0 : Rat := ((244099704421775994583395852167309043557998880830819206036589130297989073867328932580478827618512507746326316394856376764335876 : Rat) / 244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451)
def q11EdgeS001G031082P06LogH1 : Rat := ((17063445026398347070663922127637828452482591896969391553201448688062140415971048726287260431519751073 : Rat) / 51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259)
def q11EdgeS001G031082P06LogH2 : Rat := ((10735083614451415684837699342549209492771439775011230255791822546368045764256 : Rat) / 53673529632998098746328163712754426211899407385959526719114029393081378075655)
def q11EdgeS001G031082P06LogH3 : Rat := ((2251240037915681382301345656562900649926362664591679 : Rat) / 15758076552447977761817990476005941545749595469263653)
def q11EdgeS001G031082P06LogH4 : Rat := ((52456000222445108633023604 : Rat) / 472084977019475321739635211)
def q11EdgeS001G031082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P06LogP1 : Rat := ((234876327538962439225 : Rat) / 4768535121408841633733689)
def q11EdgeS001G031082P06LogP2 : Rat := ((55166889238189965522737964045361818600625 : Rat) / 22738927204109636019939380196256769907286573548721)
def q11EdgeS001G031082P06LogP3 : Rat := ((12957396346014768418507593820486150641353634205049826109515625 : Rat) / 108431372995955755043087199419705911539190721991837427715381877561780561769)
def q11EdgeS001G031082P06LogP4 : Rat := ((3043385668218719834547884152876032816684588435178420855563777841756008233250390625 : Rat) / 517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841)
def q11EdgeS001G031082P06LogP5 : Rat := ((714819249035924110626222538283845142411129895082858140704005156113903562156435276007047656434072265625 : Rat) / 2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449)
def q11EdgeS001G031082P06LogP6 : Rat := ((167894120067716872220013207991824071967450237043027146792781482255574139977646102838015337044787334605095713056172119140625 : Rat) / 11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361)
theorem q11EdgeS001G031082P06LogH6_exact : hsum (q11EdgeS001G031082P06LogY ^ 2) 6 0 = q11EdgeS001G031082P06LogH6 := by
  have hBridge1 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt2 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge6 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge8 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P06LogH5_exact : hsum (q11EdgeS001G031082P06LogY ^ 2) 5 1 = q11EdgeS001G031082P06LogH5 := by
  have hBridge1 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt2 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge6 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge8 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (234876327538962439225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4768535121408841633733689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH6)) = q11EdgeS001G031082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 5 0 q11EdgeS001G031082P06LogH6 q11EdgeS001G031082P06LogH5 q11EdgeS001G031082P06LogH6_exact hBridge32
theorem q11EdgeS001G031082P06LogH4_exact : hsum (q11EdgeS001G031082P06LogY ^ 2) 4 2 = q11EdgeS001G031082P06LogH4 := by
  have hBridge1 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt2 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge6 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge8 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogH4 = N3.frac (52456000222445108633023604) (472084977019475321739635211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52453886335497257971070579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (234876327538962439225 : Int) * (1 : Int) * (52453886335497257971070579 : Int) = (234876327538962439225 : Int) * 4768535121408841633733689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH5) = N3.frac (234876327538962439225) (52453886335497257971070579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52453886335497257971070579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472084977019475321739635211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52453886335497257971070579 + (234876327538962439225 : Int) * 9) * (472084977019475321739635211 : Int) = (52456000222445108633023604 : Int) * 9 * 52453886335497257971070579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH5)) = N3.frac (52456000222445108633023604) (472084977019475321739635211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472084977019475321739635211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472084977019475321739635211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52456000222445108633023604 : Int) * 472084977019475321739635211 = (52456000222445108633023604 : Int) * 472084977019475321739635211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH5)) = q11EdgeS001G031082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 4 1 q11EdgeS001G031082P06LogH5 q11EdgeS001G031082P06LogH4 q11EdgeS001G031082P06LogH5_exact hBridge32
theorem q11EdgeS001G031082P06LogH3_exact : hsum (q11EdgeS001G031082P06LogY ^ 2) 3 3 = q11EdgeS001G031082P06LogH3 := by
  have hBridge1 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt2 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge6 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge8 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogH3 = N3.frac (2251240037915681382301345656562900649926362664591679) (15758076552447977761817990476005941545749595469263653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P06LogH4 = N3.frac (52456000222445108633023604) (472084977019475321739635211) := rfl
  have hInt19 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472084977019475321739635211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2251153793206853965973998639429420220821370781323379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (234876327538962439225 : Int) * (52456000222445108633023604 : Int) * (2251153793206853965973998639429420220821370781323379 : Int) = (12320672689630903906716733354347014998840466900 : Int) * 4768535121408841633733689 * 472084977019475321739635211 := rfl
  have hBridge23 : ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH4) = N3.frac (12320672689630903906716733354347014998840466900) (2251153793206853965973998639429420220821370781323379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2251153793206853965973998639429420220821370781323379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15758076552447977761817990476005941545749595469263653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2251153793206853965973998639429420220821370781323379 + (12320672689630903906716733354347014998840466900 : Int) * 7) * (15758076552447977761817990476005941545749595469263653 : Int) = (2251240037915681382301345656562900649926362664591679 : Int) * 7 * 2251153793206853965973998639429420220821370781323379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH4)) = N3.frac (2251240037915681382301345656562900649926362664591679) (15758076552447977761817990476005941545749595469263653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15758076552447977761817990476005941545749595469263653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15758076552447977761817990476005941545749595469263653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2251240037915681382301345656562900649926362664591679 : Int) * 15758076552447977761817990476005941545749595469263653 = (2251240037915681382301345656562900649926362664591679 : Int) * 15758076552447977761817990476005941545749595469263653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH4)) = q11EdgeS001G031082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 3 2 q11EdgeS001G031082P06LogH4 q11EdgeS001G031082P06LogH3 q11EdgeS001G031082P06LogH4_exact hBridge32
theorem q11EdgeS001G031082P06LogH2_exact : hsum (q11EdgeS001G031082P06LogY ^ 2) 2 4 = q11EdgeS001G031082P06LogH2 := by
  have hBridge1 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt2 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge6 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge8 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogH2 = N3.frac (10735083614451415684837699342549209492771439775011230255791822546368045764256) (53673529632998098746328163712754426211899407385959526719114029393081378075655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P06LogH3 = N3.frac (2251240037915681382301345656562900649926362664591679) (15758076552447977761817990476005941545749595469263653) := rfl
  have hInt19 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15758076552447977761817990476005941545749595469263653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10734705926599619749265632742550885242379881477191905343822805878616275615131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (234876327538962439225 : Int) * (2251240037915681382301345656562900649926362664591679 : Int) * (10734705926599619749265632742550885242379881477191905343822805878616275615131 : Int) = (75537570359187114413319999664850078311659563864982393803333550354029825 : Int) * 4768535121408841633733689 * 15758076552447977761817990476005941545749595469263653 := rfl
  have hBridge23 : ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH3) = N3.frac (75537570359187114413319999664850078311659563864982393803333550354029825) (10734705926599619749265632742550885242379881477191905343822805878616275615131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10734705926599619749265632742550885242379881477191905343822805878616275615131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53673529632998098746328163712754426211899407385959526719114029393081378075655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10734705926599619749265632742550885242379881477191905343822805878616275615131 + (75537570359187114413319999664850078311659563864982393803333550354029825 : Int) * 5) * (53673529632998098746328163712754426211899407385959526719114029393081378075655 : Int) = (10735083614451415684837699342549209492771439775011230255791822546368045764256 : Int) * 5 * 10734705926599619749265632742550885242379881477191905343822805878616275615131 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH3)) = N3.frac (10735083614451415684837699342549209492771439775011230255791822546368045764256) (53673529632998098746328163712754426211899407385959526719114029393081378075655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53673529632998098746328163712754426211899407385959526719114029393081378075655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53673529632998098746328163712754426211899407385959526719114029393081378075655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10735083614451415684837699342549209492771439775011230255791822546368045764256 : Int) * 53673529632998098746328163712754426211899407385959526719114029393081378075655 = (10735083614451415684837699342549209492771439775011230255791822546368045764256 : Int) * 53673529632998098746328163712754426211899407385959526719114029393081378075655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH3)) = q11EdgeS001G031082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 2 3 q11EdgeS001G031082P06LogH3 q11EdgeS001G031082P06LogH2 q11EdgeS001G031082P06LogH3_exact hBridge32
theorem q11EdgeS001G031082P06LogH1_exact : hsum (q11EdgeS001G031082P06LogY ^ 2) 1 5 = q11EdgeS001G031082P06LogH1 := by
  have hBridge1 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt2 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge6 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge8 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogH1 = N3.frac (17063445026398347070663922127637828452482591896969391553201448688062140415971048726287260431519751073) (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P06LogH2 = N3.frac (10735083614451415684837699342549209492771439775011230255791822546368045764256) (53673529632998098746328163712754426211899407385959526719114029393081378075655) := rfl
  have hInt19 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53673529632998098746328163712754426211899407385959526719114029393081378075655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (234876327538962439225 : Int) * (10735083614451415684837699342549209492771439775011230255791822546368045764256 : Int) * (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 : Int) = (504283403037207897226786574092564685662637920535192866557378323351279028535045955482368615468320 : Int) * 4768535121408841633733689 * 53673529632998098746328163712754426211899407385959526719114029393081378075655 := rfl
  have hBridge23 : ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH2) = N3.frac (504283403037207897226786574092564685662637920535192866557378323351279028535045955482368615468320) (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 + (504283403037207897226786574092564685662637920535192866557378323351279028535045955482368615468320 : Int) * 3) * (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 : Int) = (17063445026398347070663922127637828452482591896969391553201448688062140415971048726287260431519751073 : Int) * 3 * 51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH2)) = N3.frac (17063445026398347070663922127637828452482591896969391553201448688062140415971048726287260431519751073) (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17063445026398347070663922127637828452482591896969391553201448688062140415971048726287260431519751073 : Int) * 51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 = (17063445026398347070663922127637828452482591896969391553201448688062140415971048726287260431519751073 : Int) * 51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH2)) = q11EdgeS001G031082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 1 4 q11EdgeS001G031082P06LogH2 q11EdgeS001G031082P06LogH1 q11EdgeS001G031082P06LogH2_exact hBridge32
theorem q11EdgeS001G031082P06LogH0_exact : hsum (q11EdgeS001G031082P06LogY ^ 2) 0 6 = q11EdgeS001G031082P06LogH0 := by
  have hBridge1 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt2 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge6 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge8 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P06LogH0 = N3.frac (244099704421775994583395852167309043557998880830819206036589130297989073867328932580478827618512507746326316394856376764335876) (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P06LogH1 = N3.frac (17063445026398347070663922127637828452482591896969391553201448688062140415971048726287260431519751073) (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259) := rfl
  have hInt19 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (234876327538962439225 : Int) * (17063445026398347070663922127637828452482591896969391553201448688062140415971048726287260431519751073 : Int) * (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 : Int) = (4007799302963417751838099134466759243292341026332257855081624515608568431383179400134592645548905420195259983068891038425 : Int) * 4768535121408841633733689 * 51188822228985929588300086023191207663390787777146569081004673929216367410827541040995334188712848259 := rfl
  have hBridge23 : ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH1) = N3.frac (4007799302963417751838099134466759243292341026332257855081624515608568431383179400134592645548905420195259983068891038425) (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 + (4007799302963417751838099134466759243292341026332257855081624515608568431383179400134592645548905420195259983068891038425 : Int) * 1) * (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 : Int) = (244099704421775994583395852167309043557998880830819206036589130297989073867328932580478827618512507746326316394856376764335876 : Int) * 1 * 244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH1)) = N3.frac (244099704421775994583395852167309043557998880830819206036589130297989073867328932580478827618512507746326316394856376764335876) (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244099704421775994583395852167309043557998880830819206036589130297989073867328932580478827618512507746326316394856376764335876 : Int) * 244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 = (244099704421775994583395852167309043557998880830819206036589130297989073867328932580478827618512507746326316394856376764335876 : Int) * 244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P06LogY ^ 2) * q11EdgeS001G031082P06LogH1)) = q11EdgeS001G031082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 0 5 q11EdgeS001G031082P06LogH1 q11EdgeS001G031082P06LogH0 q11EdgeS001G031082P06LogH1_exact hBridge32
theorem q11EdgeS001G031082P06LogP0_exact : (q11EdgeS001G031082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P06LogP0 := by
  have hBridge1 : q11EdgeS001G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P06LogP1_exact : (q11EdgeS001G031082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P06LogP1 := by
  have hBridge1 : q11EdgeS001G031082P06LogP1 = N3.frac (234876327538962439225) (4768535121408841633733689) := rfl
  have hBridge2 : q11EdgeS001G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt4 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge8 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge10 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (234876327538962439225 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 1 * 4768535121408841633733689 := rfl
  have hBridge15 : (q11EdgeS001G031082P06LogP0 * (q11EdgeS001G031082P06LogY ^ 2)) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234876327538962439225 : Int) * 4768535121408841633733689 = (234876327538962439225 : Int) * 4768535121408841633733689 := rfl
  have hBridge19 : (q11EdgeS001G031082P06LogP0 * (q11EdgeS001G031082P06LogY ^ 2)) = q11EdgeS001G031082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 0 q11EdgeS001G031082P06LogP0 q11EdgeS001G031082P06LogP1 q11EdgeS001G031082P06LogP0_exact hBridge19
theorem q11EdgeS001G031082P06LogP2_exact : (q11EdgeS001G031082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P06LogP2 := by
  have hBridge1 : q11EdgeS001G031082P06LogP2 = N3.frac (55166889238189965522737964045361818600625) (22738927204109636019939380196256769907286573548721) := rfl
  have hBridge2 : q11EdgeS001G031082P06LogP1 = N3.frac (234876327538962439225) (4768535121408841633733689) := rfl
  have hBridge3 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt4 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge8 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge10 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge9.trans hBridge8
  have hInt11 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22738927204109636019939380196256769907286573548721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234876327538962439225 : Int) * (234876327538962439225 : Int) * (22738927204109636019939380196256769907286573548721 : Int) = (55166889238189965522737964045361818600625 : Int) * 4768535121408841633733689 * 4768535121408841633733689 := rfl
  have hBridge15 : (q11EdgeS001G031082P06LogP1 * (q11EdgeS001G031082P06LogY ^ 2)) = N3.frac (55166889238189965522737964045361818600625) (22738927204109636019939380196256769907286573548721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22738927204109636019939380196256769907286573548721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22738927204109636019939380196256769907286573548721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55166889238189965522737964045361818600625 : Int) * 22738927204109636019939380196256769907286573548721 = (55166889238189965522737964045361818600625 : Int) * 22738927204109636019939380196256769907286573548721 := rfl
  have hBridge19 : (q11EdgeS001G031082P06LogP1 * (q11EdgeS001G031082P06LogY ^ 2)) = q11EdgeS001G031082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 1 q11EdgeS001G031082P06LogP1 q11EdgeS001G031082P06LogP2 q11EdgeS001G031082P06LogP1_exact hBridge19
theorem q11EdgeS001G031082P06LogP3_exact : (q11EdgeS001G031082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P06LogP3 := by
  have hBridge1 : q11EdgeS001G031082P06LogP3 = N3.frac (12957396346014768418507593820486150641353634205049826109515625) (108431372995955755043087199419705911539190721991837427715381877561780561769) := rfl
  have hBridge2 : q11EdgeS001G031082P06LogP2 = N3.frac (55166889238189965522737964045361818600625) (22738927204109636019939380196256769907286573548721) := rfl
  have hBridge3 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt4 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge8 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge10 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge9.trans hBridge8
  have hInt11 : (22738927204109636019939380196256769907286573548721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108431372995955755043087199419705911539190721991837427715381877561780561769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55166889238189965522737964045361818600625 : Int) * (234876327538962439225 : Int) * (108431372995955755043087199419705911539190721991837427715381877561780561769 : Int) = (12957396346014768418507593820486150641353634205049826109515625 : Int) * 22738927204109636019939380196256769907286573548721 * 4768535121408841633733689 := rfl
  have hBridge15 : (q11EdgeS001G031082P06LogP2 * (q11EdgeS001G031082P06LogY ^ 2)) = N3.frac (12957396346014768418507593820486150641353634205049826109515625) (108431372995955755043087199419705911539190721991837427715381877561780561769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108431372995955755043087199419705911539190721991837427715381877561780561769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108431372995955755043087199419705911539190721991837427715381877561780561769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12957396346014768418507593820486150641353634205049826109515625 : Int) * 108431372995955755043087199419705911539190721991837427715381877561780561769 = (12957396346014768418507593820486150641353634205049826109515625 : Int) * 108431372995955755043087199419705911539190721991837427715381877561780561769 := rfl
  have hBridge19 : (q11EdgeS001G031082P06LogP2 * (q11EdgeS001G031082P06LogY ^ 2)) = q11EdgeS001G031082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 2 q11EdgeS001G031082P06LogP2 q11EdgeS001G031082P06LogP3 q11EdgeS001G031082P06LogP2_exact hBridge19
theorem q11EdgeS001G031082P06LogP4_exact : (q11EdgeS001G031082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P06LogP4 := by
  have hBridge1 : q11EdgeS001G031082P06LogP4 = N3.frac (3043385668218719834547884152876032816684588435178420855563777841756008233250390625) (517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841) := rfl
  have hBridge2 : q11EdgeS001G031082P06LogP3 = N3.frac (12957396346014768418507593820486150641353634205049826109515625) (108431372995955755043087199419705911539190721991837427715381877561780561769) := rfl
  have hBridge3 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt4 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge8 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge10 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge9.trans hBridge8
  have hInt11 : (108431372995955755043087199419705911539190721991837427715381877561780561769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12957396346014768418507593820486150641353634205049826109515625 : Int) * (234876327538962439225 : Int) * (517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841 : Int) = (3043385668218719834547884152876032816684588435178420855563777841756008233250390625 : Int) * 108431372995955755043087199419705911539190721991837427715381877561780561769 * 4768535121408841633733689 := rfl
  have hBridge15 : (q11EdgeS001G031082P06LogP3 * (q11EdgeS001G031082P06LogY ^ 2)) = N3.frac (3043385668218719834547884152876032816684588435178420855563777841756008233250390625) (517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3043385668218719834547884152876032816684588435178420855563777841756008233250390625 : Int) * 517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841 = (3043385668218719834547884152876032816684588435178420855563777841756008233250390625 : Int) * 517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841 := rfl
  have hBridge19 : (q11EdgeS001G031082P06LogP3 * (q11EdgeS001G031082P06LogY ^ 2)) = q11EdgeS001G031082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 3 q11EdgeS001G031082P06LogP3 q11EdgeS001G031082P06LogP4 q11EdgeS001G031082P06LogP3_exact hBridge19
theorem q11EdgeS001G031082P06LogP5_exact : (q11EdgeS001G031082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P06LogP5 := by
  have hBridge1 : q11EdgeS001G031082P06LogP5 = N3.frac (714819249035924110626222538283845142411129895082858140704005156113903562156435276007047656434072265625) (2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449) := rfl
  have hBridge2 : q11EdgeS001G031082P06LogP4 = N3.frac (3043385668218719834547884152876032816684588435178420855563777841756008233250390625) (517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841) := rfl
  have hBridge3 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt4 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge8 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge10 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge9.trans hBridge8
  have hInt11 : (517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3043385668218719834547884152876032816684588435178420855563777841756008233250390625 : Int) * (234876327538962439225 : Int) * (2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449 : Int) = (714819249035924110626222538283845142411129895082858140704005156113903562156435276007047656434072265625 : Int) * 517058810393797268568687737607991996599906947243904738191966403325417852634621626676720547360735841 * 4768535121408841633733689 := rfl
  have hBridge15 : (q11EdgeS001G031082P06LogP4 * (q11EdgeS001G031082P06LogY ^ 2)) = N3.frac (714819249035924110626222538283845142411129895082858140704005156113903562156435276007047656434072265625) (2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (714819249035924110626222538283845142411129895082858140704005156113903562156435276007047656434072265625 : Int) * 2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449 = (714819249035924110626222538283845142411129895082858140704005156113903562156435276007047656434072265625 : Int) * 2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449 := rfl
  have hBridge19 : (q11EdgeS001G031082P06LogP4 * (q11EdgeS001G031082P06LogY ^ 2)) = q11EdgeS001G031082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 4 q11EdgeS001G031082P06LogP4 q11EdgeS001G031082P06LogP5 q11EdgeS001G031082P06LogP4_exact hBridge19
theorem q11EdgeS001G031082P06LogP6_exact : (q11EdgeS001G031082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P06LogP6 := by
  have hBridge1 : q11EdgeS001G031082P06LogP6 = N3.frac (167894120067716872220013207991824071967450237043027146792781482255574139977646102838015337044787334605095713056172119140625) (11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361) := rfl
  have hBridge2 : q11EdgeS001G031082P06LogP5 = N3.frac (714819249035924110626222538283845142411129895082858140704005156113903562156435276007047656434072265625) (2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449) := rfl
  have hBridge3 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hInt4 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge8 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge10 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge9.trans hBridge8
  have hInt11 : (2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (714819249035924110626222538283845142411129895082858140704005156113903562156435276007047656434072265625 : Int) * (234876327538962439225 : Int) * (11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361 : Int) = (167894120067716872220013207991824071967450237043027146792781482255574139977646102838015337044787334605095713056172119140625 : Int) * 2465613097196697284501454687557318957563187762523160341199333824984580457564621711122007000261282412534405263988619271447449 * 4768535121408841633733689 := rfl
  have hBridge15 : (q11EdgeS001G031082P06LogP5 * (q11EdgeS001G031082P06LogY ^ 2)) = N3.frac (167894120067716872220013207991824071967450237043027146792781482255574139977646102838015337044787334605095713056172119140625) (11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167894120067716872220013207991824071967450237043027146792781482255574139977646102838015337044787334605095713056172119140625 : Int) * 11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361 = (167894120067716872220013207991824071967450237043027146792781482255574139977646102838015337044787334605095713056172119140625 : Int) * 11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361 := rfl
  have hBridge19 : (q11EdgeS001G031082P06LogP5 * (q11EdgeS001G031082P06LogY ^ 2)) = q11EdgeS001G031082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06LogY ^ 2) 5 q11EdgeS001G031082P06LogP5 q11EdgeS001G031082P06LogP6 q11EdgeS001G031082P06LogP5_exact hBridge19
def q11EdgeS001G031082P06LogPositive : QI := ⟨((746689896953 : Rat) / 1099511627776), ((746689896955 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082P06LogPositive_exact : logPos q11EdgeS001G031082P06LogArgument q11EdgeS001G031082P06LogK = q11EdgeS001G031082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P06LogArgument q11EdgeS001G031082P06LogK q11EdgeS001G031082P06LogDown q11EdgeS001G031082P06LogUp q11EdgeS001G031082P06LogY q11EdgeS001G031082P06LogH0 q11EdgeS001G031082P06LogP6 q11EdgeS001G031082P06LogPositive
    q11EdgeS001G031082P06LogDown_exact q11EdgeS001G031082P06LogUp_exact q11EdgeS001G031082P06LogY_exact q11EdgeS001G031082P06LogH0_exact q11EdgeS001G031082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P06LogDown = N3.frac (1084185952341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082P06LogUp = N3.frac (542092976171) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G031082P06LogY = N3.frac (-15325675435) (2183697580117) := rfl
  have hBridge7 : q11EdgeS001G031082P06LogH0 = N3.frac (244099704421775994583395852167309043557998880830819206036589130297989073867328932580478827618512507746326316394856376764335876) (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451) := rfl
  have hBridge8 : q11EdgeS001G031082P06LogP6 = N3.frac (167894120067716872220013207991824071967450237043027146792781482255574139977646102838015337044787334605095713056172119140625) (11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1084185952341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1084185952340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183697580117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183697580116 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15325675435 : Int) * 1 < (0 : Int) * 2183697580117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15325675434 rfl
  have hBridge16 : q11EdgeS001G031082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082P06LogY) = N3.frac (15325675435) (2183697580117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15325675435) (2183697580117))
  have hInt18 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15325675435 : Int) * (244099704421775994583395852167309043557998880830819206036589130297989073867328932580478827618512507746326316394856376764335876 : Int) * (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 : Int) = (-3740992843747573239259442870441419718910168445706378296881157745395905379266923471113415528970636691208120438666688133730287118902406060 : Int) * 2183697580117 * 244095696622473031165644014068174576798755588489792873778734048673473465298897549401078693025866958840906121134873307873297451 := rfl
  have hBridge22 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0) = N3.frac (-3740992843747573239259442870441419718910168445706378296881157745395905379266923471113415528970636691208120438666688133730287118902406060) (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3740992843747573239259442870441419718910168445706378296881157745395905379266923471113415528970636691208120438666688133730287118902406060 : Int) * (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 : Int) = (-7481985687495146478518885740882839437820336891412756593762315490791810758533846942226831057941273382416240877333376267460574237804812120 : Int) * 1 * 533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) = N3.frac (-7481985687495146478518885740882839437820336891412756593762315490791810758533846942226831057941273382416240877333376267460574237804812120) (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25674524366900235644013848322110411361743437294949145654653496673692011255181026122370124994363203583535187240280048762258172622331478675425132296795252302275237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15325675435 : Int) * (167894120067716872220013207991824071967450237043027146792781482255574139977646102838015337044787334605095713056172119140625 : Int) * (25674524366900235644013848322110411361743437294949145654653496673692011255181026122370124994363203583535187240280048762258172622331478675425132296795252302275237 : Int) = (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875 : Int) * 2183697580117 * 11757362649788082933163594300878545109044196274280330837094529346756867002440178865374125691486286703505570444406453488977451522440720407493224409361 := rfl
  have hBridge32 : ((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) = N3.frac (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875) (25674524366900235644013848322110411361743437294949145654653496673692011255181026122370124994363203583535187240280048762258172622331478675425132296795252302275237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2183697580117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15325675435 : Int) * (-15325675435 : Int) * (4768535121408841633733689 : Int) = (234876327538962439225 : Int) * 2183697580117 * 2183697580117 := rfl
  have hBridge37 : (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) = N3.frac (234876327538962439225) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082P06LogY ^ 2) = (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogY) := pow_two q11EdgeS001G031082P06LogY
  have hBridge39 : (q11EdgeS001G031082P06LogY ^ 2) = N3.frac (234876327538962439225) (4768535121408841633733689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4768535121408841633733689 - (234876327538962439225 : Int) * 1) * (4768535121408841633733689 : Int) = (4768300245081302671294464 : Int) * 1 * 4768535121408841633733689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2)) = N3.frac (4768300245081302671294464) (4768535121408841633733689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25674524366900235644013848322110411361743437294949145654653496673692011255181026122370124994363203583535187240280048762258172622331478675425132296795252302275237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4768535121408841633733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25673259756733576014473572708730700292863075331331909172409256281109085788917520075631296824080010308235802651459213509418975903687417982127688750969119479693312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4768300245081302671294464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875 : Int) * 4768535121408841633733689 * (25673259756733576014473572708730700292863075331331909172409256281109085788917520075631296824080010308235802651459213509418975903687417982127688750969119479693312 : Int) = (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875 : Int) * 25674524366900235644013848322110411361743437294949145654653496673692011255181026122370124994363203583535187240280048762258172622331478675425132296795252302275237 * (4768300245081302671294464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))) = N3.frac (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875) (25673259756733576014473572708730700292863075331331909172409256281109085788917520075631296824080010308235802651459213509418975903687417982127688750969119479693312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25673259756733576014473572708730700292863075331331909172409256281109085788917520075631296824080010308235802651459213509418975903687417982127688750969119479693312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875 : Int) * (12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656 : Int) = (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875 : Int) * 1 * 25673259756733576014473572708730700292863075331331909172409256281109085788917520075631296824080010308235802651459213509418975903687417982127688750969119479693312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2)))) = N3.frac (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875) (12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G031082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G031082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G031082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((542092976171 : Int) * 1099511627776 - (1084185952341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G031082P06LogUp - q11EdgeS001G031082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084185952341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1084185952341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1084185952341 : Int) = (1 : Int) * 1099511627776 * (1084185952341 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082P06LogUp - q11EdgeS001G031082P06LogDown) / q11EdgeS001G031082P06LogDown) = N3.frac (1) (1084185952341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7481985687495146478518885740882839437820336891412756593762315490791810758533846942226831057941273382416240877333376267460574237804812120 : Int) * 12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656 - (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875 : Int) * 533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767) * (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) = (-5946059031229650968802132127762171148721141932281954774458220096817830947043565794743676022039672270239790626329998849183884786906050294477232163425560596564155 : Int) * 533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 * 12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) = N3.frac (-5946059031229650968802132127762171148721141932281954774458220096817830947043565794743676022039672270239790626329998849183884786906050294477232163425560596564155) (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5946059031229650968802132127762171148721141932281954774458220096817830947043565794743676022039672270239790626329998849183884786906050294477232163425560596564155 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648) * (201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 : Int) = (137175167386750989673990508920278715713642250164899210742474062545099582059205776839795045025009741268680178737737907006803420106485984020115822299239552763479085285630090234633 : Int) * 423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) + ((q11EdgeS001G031082P06LogK : Rat) * L2.lo)) = N3.frac (137175167386750989673990508920278715713642250164899210742474062545099582059205776839795045025009741268680178737737907006803420106485984020115822299239552763479085285630090234633) (201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7481985687495146478518885740882839437820336891412756593762315490791810758533846942226831057941273382416240877333376267460574237804812120 : Int) * 12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656 + (2573090791602749005117290337095843860593224217435248181640270197927140988876662327388055435100542748756440795408785821445369873046875 : Int) * 533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767) * (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) = (-5946059031229650968802131957938178902939707594540792526132525297665032596317185806485842958848367004380077018718340132548063368980957797497367948031148975470405 : Int) * 533031182031467728276510757308539128018943151082090957025172763783978100062212950735037004630074762506872735913795712182294767390044381767 * 12836629878366788007236786354365350146431537665665954586204628140554542894458760037815648412040005154117901325729606754709487951843708991063844375484559739846656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) = N3.frac (-5946059031229650968802131957938178902939707594540792526132525297665032596317185806485842958848367004380077018718340132548063368980957797497367948031148975470405) (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084185952341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5946059031229650968802131957938178902939707594540792526132525297665032596317185806485842958848367004380077018718340132548063368980957797497367948031148975470405 : Int) * 1084185952341 + (1 : Int) * 423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648) * (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) = (-5946059030838934980394942328357032765743783364332328636659540948358074350906690805133749913294081249289137851486001295046828636770101722203984627168803812030277 : Int) * 423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 * 1084185952341 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) + ((q11EdgeS001G031082P06LogUp - q11EdgeS001G031082P06LogDown) / q11EdgeS001G031082P06LogDown)) = N3.frac (-5946059030838934980394942328357032765743783364332328636659540948358074350906690805133749913294081249289137851486001295046828636770101722203984627168803812030277) (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5946059030838934980394942328357032765743783364332328636659540948358074350906690805133749913294081249289137851486001295046828636770101722203984627168803812030277 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648) * (201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 : Int) = (137175167386937297575769110845838352014309141509753414296928350975993829637579508318604509491229991447111961065600321235349060524483833291498469164448941105973565830860474332407 : Int) * 423608785986104004238813949694056554832240742966976501344752728638299915517139081247916397597320170085890743749077022905413102410842396705106864390990471414939648 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) + ((q11EdgeS001G031082P06LogUp - q11EdgeS001G031082P06LogDown) / q11EdgeS001G031082P06LogDown)) + ((q11EdgeS001G031082P06LogK : Rat) * L2.hi)) = N3.frac (137175167386937297575769110845838352014309141509753414296928350975993829637579508318604509491229991447111961065600321235349060524483833291498469164448941105973565830860474332407) (201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746689896953 : Int) * 201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 ≤ (137175167386750989673990508920278715713642250164899210742474062545099582059205776839795045025009741268680178737737907006803420106485984020115822299239552763479085285630090234633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51805011614738583340179260838511278149991875160026376003751400088208322458128180495663410336999244818834038906305538785510288849469984003832873527015723462670415687091599966208 rfl
  have hInt115 : (137175167386750989673990508920278715713642250164899210742474062545099582059205776839795045025009741268680178737737907006803420106485984020115822299239552763479085285630090234633 : Int) * 1099511627776 < ((746689896953 : Int)+1) * 201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150187398084751012186904112085366702479090205188454087665430771084076717213359189636743013993387951762954378790207171263839067997741089254141209606200405561329584312908400033791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) + ((q11EdgeS001G031082P06LogK : Rat) * L2.lo))) = N3.frac (746689896953) 1099511627776 := root129_rdn_cert (746689896953 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746689896955 : Int)-1) * 201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 < (137175167386937297575769110845838352014309141509753414296928350975993829637579508318604509491229991447111961065600321235349060524483833291498469164448941105973565830860474332407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54660306267370716550699576623425954451280906365625640370908271128370915931566736171915225828095482517959208207193209837353231247288539671617029927224491020494027964287478136831 rfl
  have hInt119 : (137175167386937297575769110845838352014309141509753414296928350975993829637579508318604509491229991447111961065600321235349060524483833291498469164448941105973565830860474332407 : Int) * 1099511627776 ≤ (746689896955 : Int) * 201992409699489595527083372923877980629082080348480463669182171172285039671487370132406424330387196581788417696512710049349356847211073257974083133216129024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147332103432118878976383796300452026177801173982854823298273900043914123739920633960491198502291714063829209489319500211996125599922533586357053205991638003505972035712521863168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) + ((q11EdgeS001G031082P06LogUp - q11EdgeS001G031082P06LogDown) / q11EdgeS001G031082P06LogDown)) + ((q11EdgeS001G031082P06LogK : Rat) * L2.hi))) = N3.frac (746689896955) 1099511627776 := root129_rup_cert (746689896955 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082P06LogPositive.lo = N3.frac (746689896953) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G031082P06LogPositive.hi = N3.frac (746689896955) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746689896953 : Int) * 1099511627776 = (746689896953 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) + ((q11EdgeS001G031082P06LogK : Rat) * L2.lo))) = q11EdgeS001G031082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746689896955 : Int) * 1099511627776 = (746689896955 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082P06LogY * q11EdgeS001G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P06LogY) * q11EdgeS001G031082P06LogP6) / ((1 : Rat) - (q11EdgeS001G031082P06LogY ^ 2))))) + ((q11EdgeS001G031082P06LogUp - q11EdgeS001G031082P06LogDown) / q11EdgeS001G031082P06LogDown)) + ((q11EdgeS001G031082P06LogK : Rat) * L2.hi))) = q11EdgeS001G031082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082P06LogValue : QI := ⟨((746689896953 : Rat) / 1099511627776), ((746689896955 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082P06LogValue_exact : logI q11EdgeS001G031082P06LogArgument = q11EdgeS001G031082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P06LogArgument q11EdgeS001G031082P06LogK q11EdgeS001G031082P06LogPositive q11EdgeS001G031082P06LogValue q11EdgeS001G031082P06LogK_exact q11EdgeS001G031082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P06LogArgument = N3.frac (79361057387435563624431416071060855177281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (79361057387435563624431416071060855177281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79361057387435563624431416071060855177280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P06LogPositive.lo = N3.frac (746689896953) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G031082P06LogPositive.hi = N3.frac (746689896955) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G031082P06LogValue.lo = N3.frac (746689896953) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G031082P06LogValue.hi = N3.frac (746689896955) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746689896953 : Int) * 1099511627776 = (746689896953 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G031082P06LogPositive.lo = q11EdgeS001G031082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746689896955 : Int) * 1099511627776 = (746689896955 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G031082P06LogPositive.hi = q11EdgeS001G031082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P06AtanMagnitude : Rat := ((93528929029312481803 : Rat) / 8380614530000000000)
def q11EdgeS001G031082P06AtanReduced : Rat := ((8380614530000000000 : Rat) / 93528929029312481803)
def q11EdgeS001G031082P06AtanRatio : Rat := ((8380614530000000000 : Rat) / 93528929029312481803)
def q11EdgeS001G031082P06AtanDown : Rat := ((98521208563 : Rat) / 1099511627776)
def q11EdgeS001G031082P06AtanUp : Rat := ((24630302141 : Rat) / 274877906944)
def q11EdgeS001G031082P06AtanIndex : Nat := 0
theorem q11EdgeS001G031082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P06AtanArgument = q11EdgeS001G031082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P06AtanArgument = N3.frac (93528929029312481803) (8380614530000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt5 : (0 : Int) * 8380614530000000000 ≤ (93528929029312481803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93528929029312481803 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P06AtanMagnitude = N3.frac (93528929029312481803) (8380614530000000000) := rfl
  have hInt8 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93528929029312481803 : Int) * 8380614530000000000 = (93528929029312481803 : Int) * 8380614530000000000 := rfl
  have hBridge11 : q11EdgeS001G031082P06AtanArgument = q11EdgeS001G031082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P06AtanMagnitude = q11EdgeS001G031082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P06AtanMagnitude = N3.frac (93528929029312481803) (8380614530000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt5 : (1 : Int) * 8380614530000000000 < (93528929029312481803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85148314499312481802 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8380614530000000000 * (93528929029312481803 : Int) = (8380614530000000000 : Int) * 1 * (93528929029312481803 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P06AtanMagnitude) = N3.frac (8380614530000000000) (93528929029312481803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P06AtanReduced = N3.frac (8380614530000000000) (93528929029312481803) := rfl
  have hInt14 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8380614530000000000 : Int) * 93528929029312481803 = (8380614530000000000 : Int) * 93528929029312481803 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P06AtanMagnitude) = q11EdgeS001G031082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P06AtanIndex_exact : atIdx q11EdgeS001G031082P06AtanReduced = q11EdgeS001G031082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P06AtanReduced = N3.frac (8380614530000000000) (93528929029312481803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (93528929029312481803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93528929029312481802 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8380614530000000000 : Int) * 8 < (1 : Int) * 93528929029312481803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26484012789312481802 rfl
  have hBridge13 : q11EdgeS001G031082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P06AtanIndex]
theorem q11EdgeS001G031082P06AtanRatio_exact : (q11EdgeS001G031082P06AtanReduced - (q11EdgeS001G031082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P06AtanReduced * ((q11EdgeS001G031082P06AtanIndex : Rat) / 4)) = q11EdgeS001G031082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P06AtanReduced = N3.frac (8380614530000000000) (93528929029312481803) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8380614530000000000 : Int) * 1 - (0 : Int) * 93528929029312481803) * (93528929029312481803 : Int) = (8380614530000000000 : Int) * 93528929029312481803 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P06AtanReduced - ((q11EdgeS001G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (8380614530000000000) (93528929029312481803) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8380614530000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 93528929029312481803 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P06AtanReduced * ((q11EdgeS001G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P06AtanReduced * ((q11EdgeS001G031082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8380614530000000000 : Int) * 1 * (93528929029312481803 : Int) = (8380614530000000000 : Int) * 93528929029312481803 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P06AtanReduced - ((q11EdgeS001G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P06AtanReduced * ((q11EdgeS001G031082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8380614530000000000) (93528929029312481803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P06AtanRatio = N3.frac (8380614530000000000) (93528929029312481803) := rfl
  have hInt35 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (93528929029312481803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8380614530000000000 : Int) * 93528929029312481803 = (8380614530000000000 : Int) * 93528929029312481803 := rfl
  have hBridge38 : ((q11EdgeS001G031082P06AtanReduced - ((q11EdgeS001G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P06AtanReduced * ((q11EdgeS001G031082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P06AtanDown_exact : rdn q11EdgeS001G031082P06AtanRatio = q11EdgeS001G031082P06AtanDown := by
  have hBridge1 : q11EdgeS001G031082P06AtanRatio = N3.frac (8380614530000000000) (93528929029312481803) := rfl
  have hInt2 : 0 < (93528929029312481803 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98521208563 : Int) * 93528929029312481803 ≤ (8380614530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72577025067494720911 rfl
  have hInt4 : (8380614530000000000 : Int) * 1099511627776 < ((98521208563 : Int)+1) * 93528929029312481803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20951903961817760891 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P06AtanRatio) = N3.frac (98521208563) 1099511627776 := root129_rdn_cert (98521208563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98521208563 : Int) * 1099511627776 = (98521208563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P06AtanRatio) = q11EdgeS001G031082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P06AtanUp_exact : rup q11EdgeS001G031082P06AtanRatio = q11EdgeS001G031082P06AtanUp := by
  have hBridge1 : q11EdgeS001G031082P06AtanRatio = N3.frac (8380614530000000000) (93528929029312481803) := rfl
  have hInt2 : 0 < (93528929029312481803 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98521208564 : Int)-1) * 93528929029312481803 < (8380614530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72577025067494720910 rfl
  have hInt4 : (8380614530000000000 : Int) * 1099511627776 ≤ (98521208564 : Int) * 93528929029312481803 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20951903961817760892 rfl
  have hBridge5 : (rup q11EdgeS001G031082P06AtanRatio) = N3.frac (98521208564) 1099511627776 := root129_rup_cert (98521208564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P06AtanUp = N3.frac (24630302141) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98521208564 : Int) * 274877906944 = (24630302141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P06AtanRatio) = q11EdgeS001G031082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P06AtanH0 : Rat := ((8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G031082P06AtanH1 : Rat := ((2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G031082P06AtanH2 : Rat := ((1217446528014112376909756655358590849663381749958731874687040740806514258013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G031082P06AtanH3 : Rat := ((143791052515601100326295757419907116125588553007279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G031082P06AtanH4 : Rat := ((13210826158930493621043215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G031082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P06AtanP1 : Rat := ((9706428536714144524969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G031082P06AtanP2 : Rat := ((94214754938338688888484534633311198664450961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G031082P06AtanP3 : Rat := ((914488785913020521670523038621753181485000951196795414770540545209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G031082P06AtanP4 : Rat := ((8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G031082P06AtanP5 : Rat := ((86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G031082P06AtanP6 : Rat := ((836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G031082P06AtanH6_exact : hsum (-q11EdgeS001G031082P06AtanDown ^ 2) 6 0 = q11EdgeS001G031082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge8 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (-9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P06AtanH5_exact : hsum (-q11EdgeS001G031082P06AtanDown ^ 2) 5 1 = q11EdgeS001G031082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge8 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (-9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9706428536714144524969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH6)) = q11EdgeS001G031082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P06AtanDown ^ 2) 5 0 q11EdgeS001G031082P06AtanH6 q11EdgeS001G031082P06AtanH5 q11EdgeS001G031082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bedb0d623530fccf : q11EdgeS001G031082P06AtanH4 = N3.frac (13210826158930493621043215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanH4_exact : hsum (-q11EdgeS001G031082P06AtanDown ^ 2) 4 2 = q11EdgeS001G031082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge8 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (-9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P06AtanH4 = N3.frac (13210826158930493621043215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bedb0d623530fccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9706428536714144524969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9706428536714144524969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH5) = N3.frac (-9706428536714144524969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9706428536714144524969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13210826158930493621043215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH5)) = N3.frac (13210826158930493621043215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13210826158930493621043215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13210826158930493621043215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH5)) = q11EdgeS001G031082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P06AtanDown ^ 2) 4 1 q11EdgeS001G031082P06AtanH5 q11EdgeS001G031082P06AtanH4 q11EdgeS001G031082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f7e1e7a0d13058a : q11EdgeS001G031082P06AtanH3 = N3.frac (143791052515601100326295757419907116125588553007279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanH3_exact : hsum (-q11EdgeS001G031082P06AtanDown ^ 2) 3 3 = q11EdgeS001G031082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge8 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (-9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P06AtanH3 = N3.frac (143791052515601100326295757419907116125588553007279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f7e1e7a0d13058a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P06AtanH4 = N3.frac (13210826158930493621043215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bedb0d623530fccf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9706428536714144524969 : Int) * (13210826158930493621043215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-128229940022612653695577288429271831478395535335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH4) = N3.frac (-128229940022612653695577288429271831478395535335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-128229940022612653695577288429271831478395535335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143791052515601100326295757419907116125588553007279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH4)) = N3.frac (143791052515601100326295757419907116125588553007279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143791052515601100326295757419907116125588553007279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143791052515601100326295757419907116125588553007279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH4)) = q11EdgeS001G031082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P06AtanDown ^ 2) 3 2 q11EdgeS001G031082P06AtanH4 q11EdgeS001G031082P06AtanH3 q11EdgeS001G031082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3ad193b6d07693bd : q11EdgeS001G031082P06AtanH2 = N3.frac (1217446528014112376909756655358590849663381749958731874687040740806514258013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanH2_exact : hsum (-q11EdgeS001G031082P06AtanDown ^ 2) 2 4 = q11EdgeS001G031082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge8 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (-9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P06AtanH2 = N3.frac (1217446528014112376909756655358590849663381749958731874687040740806514258013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ad193b6d07693bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P06AtanH3 = N3.frac (143791052515601100326295757419907116125588553007279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f7e1e7a0d13058a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9706428536714144524969 : Int) * (143791052515601100326295757419907116125588553007279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1395697575461592698293702531250336361012918115214412658246471337854249351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH3) = N3.frac (-1395697575461592698293702531250336361012918115214412658246471337854249351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1395697575461592698293702531250336361012918115214412658246471337854249351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217446528014112376909756655358590849663381749958731874687040740806514258013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH3)) = N3.frac (1217446528014112376909756655358590849663381749958731874687040740806514258013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217446528014112376909756655358590849663381749958731874687040740806514258013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217446528014112376909756655358590849663381749958731874687040740806514258013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH3)) = q11EdgeS001G031082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P06AtanDown ^ 2) 2 3 q11EdgeS001G031082P06AtanH3 q11EdgeS001G031082P06AtanH2 q11EdgeS001G031082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d75627820af78ad : q11EdgeS001G031082P06AtanH1 = N3.frac (2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanH1_exact : hsum (-q11EdgeS001G031082P06AtanDown ^ 2) 1 5 = q11EdgeS001G031082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge8 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (-9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P06AtanH1 = N3.frac (2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d75627820af78ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P06AtanH2 = N3.frac (1217446528014112376909756655358590849663381749958731874687040740806514258013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ad193b6d07693bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9706428536714144524969 : Int) * (1217446528014112376909756655358590849663381749958731874687040740806514258013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11817057721439736558371446130724945186743581722747137744213450825960945194051867837697419386826597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH2) = N3.frac (-11817057721439736558371446130724945186743581722747137744213450825960945194051867837697419386826597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11817057721439736558371446130724945186743581722747137744213450825960945194051867837697419386826597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH2)) = N3.frac (2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH2)) = q11EdgeS001G031082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P06AtanDown ^ 2) 1 4 q11EdgeS001G031082P06AtanH2 q11EdgeS001G031082P06AtanH1 q11EdgeS001G031082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0e89fb51e01f301 : q11EdgeS001G031082P06AtanH0 = N3.frac (8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanH0_exact : hsum (-q11EdgeS001G031082P06AtanDown ^ 2) 0 6 = q11EdgeS001G031082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge8 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (-9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P06AtanH0 = N3.frac (8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0e89fb51e01f301
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P06AtanH1 = N3.frac (2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d75627820af78ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9706428536714144524969 : Int) * (2455247968767211408607878624495107747179380141599186811544619606208702838082587967438823791024918683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23831688948751499451992631455166813267497476766783957722825773204496458092932737303254609986276725447560324366512888095827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH1) = N3.frac (-23831688948751499451992631455166813267497476766783957722825773204496458092932737303254609986276725447560324366512888095827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23831688948751499451992631455166813267497476766783957722825773204496458092932737303254609986276725447560324366512888095827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH1)) = N3.frac (8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P06AtanDown ^ 2)) * q11EdgeS001G031082P06AtanH1)) = q11EdgeS001G031082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P06AtanDown ^ 2) 0 5 q11EdgeS001G031082P06AtanH1 q11EdgeS001G031082P06AtanH0 q11EdgeS001G031082P06AtanH1_exact hBridge33
theorem q11EdgeS001G031082P06AtanP0_exact : (q11EdgeS001G031082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_95ac8b7d9d105f05 : q11EdgeS001G031082P06AtanP1 = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanP1_exact : (q11EdgeS001G031082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P06AtanP1 = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95ac8b7d9d105f05
  have hBridge2 : q11EdgeS001G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge10 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9706428536714144524969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P06AtanP0 * (q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9706428536714144524969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9706428536714144524969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P06AtanP0 * (q11EdgeS001G031082P06AtanDown ^ 2)) = q11EdgeS001G031082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06AtanDown ^ 2) 0 q11EdgeS001G031082P06AtanP0 q11EdgeS001G031082P06AtanP1 q11EdgeS001G031082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5b050bae1b9a2973 : q11EdgeS001G031082P06AtanP2 = N3.frac (94214754938338688888484534633311198664450961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanP2_exact : (q11EdgeS001G031082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P06AtanP2 = N3.frac (94214754938338688888484534633311198664450961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b050bae1b9a2973
  have hBridge2 : q11EdgeS001G031082P06AtanP1 = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95ac8b7d9d105f05
  have hBridge3 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge10 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9706428536714144524969 : Int) * (9706428536714144524969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (94214754938338688888484534633311198664450961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P06AtanP1 * (q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (94214754938338688888484534633311198664450961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94214754938338688888484534633311198664450961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (94214754938338688888484534633311198664450961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P06AtanP1 * (q11EdgeS001G031082P06AtanDown ^ 2)) = q11EdgeS001G031082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06AtanDown ^ 2) 1 q11EdgeS001G031082P06AtanP1 q11EdgeS001G031082P06AtanP2 q11EdgeS001G031082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ffae03117fbc56ca : q11EdgeS001G031082P06AtanP3 = N3.frac (914488785913020521670523038621753181485000951196795414770540545209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanP3_exact : (q11EdgeS001G031082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P06AtanP3 = N3.frac (914488785913020521670523038621753181485000951196795414770540545209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffae03117fbc56ca
  have hBridge2 : q11EdgeS001G031082P06AtanP2 = N3.frac (94214754938338688888484534633311198664450961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b050bae1b9a2973
  have hBridge3 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge10 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94214754938338688888484534633311198664450961 : Int) * (9706428536714144524969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (914488785913020521670523038621753181485000951196795414770540545209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P06AtanP2 * (q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (914488785913020521670523038621753181485000951196795414770540545209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (914488785913020521670523038621753181485000951196795414770540545209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (914488785913020521670523038621753181485000951196795414770540545209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P06AtanP2 * (q11EdgeS001G031082P06AtanDown ^ 2)) = q11EdgeS001G031082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06AtanDown ^ 2) 2 q11EdgeS001G031082P06AtanP2 q11EdgeS001G031082P06AtanP3 q11EdgeS001G031082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1f87572dd1edab8d : q11EdgeS001G031082P06AtanP4 = N3.frac (8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanP4_exact : (q11EdgeS001G031082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P06AtanP4 = N3.frac (8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f87572dd1edab8d
  have hBridge2 : q11EdgeS001G031082P06AtanP3 = N3.frac (914488785913020521670523038621753181485000951196795414770540545209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ffae03117fbc56ca
  have hBridge3 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge10 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (914488785913020521670523038621753181485000951196795414770540545209 : Int) * (9706428536714144524969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P06AtanP3 * (q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P06AtanP3 * (q11EdgeS001G031082P06AtanDown ^ 2)) = q11EdgeS001G031082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06AtanDown ^ 2) 3 q11EdgeS001G031082P06AtanP3 q11EdgeS001G031082P06AtanP4 q11EdgeS001G031082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dbb85214281fe668 : q11EdgeS001G031082P06AtanP5 = N3.frac (86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanP5_exact : (q11EdgeS001G031082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P06AtanP5 = N3.frac (86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbb85214281fe668
  have hBridge2 : q11EdgeS001G031082P06AtanP4 = N3.frac (8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f87572dd1edab8d
  have hBridge3 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge10 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8876420048091214365101702791523959436861102454945288815973679253678020687817635573823521 : Int) * (9706428536714144524969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P06AtanP4 * (q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P06AtanP4 * (q11EdgeS001G031082P06AtanDown ^ 2)) = q11EdgeS001G031082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06AtanDown ^ 2) 4 q11EdgeS001G031082P06AtanP4 q11EdgeS001G031082P06AtanP5 q11EdgeS001G031082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06f316a4be930661 : q11EdgeS001G031082P06AtanP6 = N3.frac (836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanP6_exact : (q11EdgeS001G031082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P06AtanP6 = N3.frac (836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06f316a4be930661
  have hBridge2 : q11EdgeS001G031082P06AtanP5 = N3.frac (86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbb85214281fe668
  have hBridge3 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98521208563 : Int) * (98521208563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9706428536714144524969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P06AtanDown ^ 2) = (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanDown) := pow_two q11EdgeS001G031082P06AtanDown
  have hBridge10 : (q11EdgeS001G031082P06AtanDown ^ 2) = N3.frac (9706428536714144524969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86158336858654102222985698935786923277080994388719802443249115939179554590056506027987038864564210135583995849 : Int) * (9706428536714144524969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P06AtanP5 * (q11EdgeS001G031082P06AtanDown ^ 2)) = N3.frac (836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P06AtanP5 * (q11EdgeS001G031082P06AtanDown ^ 2)) = q11EdgeS001G031082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P06AtanDown ^ 2) 5 q11EdgeS001G031082P06AtanP5 q11EdgeS001G031082P06AtanP6 q11EdgeS001G031082P06AtanP5_exact hBridge19
def q11EdgeS001G031082P06AtanSeries : QI := ⟨((13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Rat) / (45045 * 2 ^ 520)), ((13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G031082P06AtanShifted : QI := ⟨((13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Rat) / (45045 * 2 ^ 520)), ((13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G031082P06AtanPositive : QI := ⟨((4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G031082P06AtanValue : QI := ⟨((814425014613 : Rat) / 549755813888), ((407212507307 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_454a0248bf21b095 : q11EdgeS001G031082P06AtanSeries.lo = N3.frac (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72cca2241fc9640e : q11EdgeS001G031082P06AtanSeries.hi = N3.frac (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanSeries_exact : atser q11EdgeS001G031082P06AtanRatio = q11EdgeS001G031082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P06AtanRatio q11EdgeS001G031082P06AtanDown q11EdgeS001G031082P06AtanUp q11EdgeS001G031082P06AtanH0 q11EdgeS001G031082P06AtanP6 q11EdgeS001G031082P06AtanSeries
    q11EdgeS001G031082P06AtanDown_exact q11EdgeS001G031082P06AtanUp_exact q11EdgeS001G031082P06AtanH0_exact q11EdgeS001G031082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P06AtanDown = N3.frac (98521208563) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082P06AtanUp = N3.frac (24630302141) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G031082P06AtanH0 = N3.frac (8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0e89fb51e01f301
  have hBridge7 : q11EdgeS001G031082P06AtanP6 = N3.frac (836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06f316a4be930661
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (98521208563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98521208563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (98521208563 : Int) * (8923664138622386763705767299535269331284933095386475514235408897208847552195422002088466539129400860477844166519057176452013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (879170175747379909847906498883459562761900434270072127227479395441498698258717199601556833478414502620369348970236933795350665134187319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanH0) = N3.frac (879170175747379909847906498883459562761900434270072127227479395441498698258717199601556833478414502620369348970236933795350665134187319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (98521208563 : Int) * (836289739560670280918692040798944312591679599875838822446106197356702534584008841270822315701371777353556075308114474862982972853681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (82392275850353748738466257796720897771067532917839905530785154497026529715701855495478647331729478501851698285146480664255166316835273083270403 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanP6) = N3.frac (82392275850353748738466257796720897771067532917839905530785154497026529715701855495478647331729478501851698285146480664255166316835273083270403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (82392275850353748738466257796720897771067532917839905530785154497026529715701855495478647331729478501851698285146480664255166316835273083270403 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (82392275850353748738466257796720897771067532917839905530785154497026529715701855495478647331729478501851698285146480664255166316835273083270403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanP6) / (13 : Rat)) = N3.frac (82392275850353748738466257796720897771067532917839905530785154497026529715701855495478647331729478501851698285146480664255166316835273083270403) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((879170175747379909847906498883459562761900434270072127227479395441498698258717199601556833478414502620369348970236933795350665134187319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (82392275850353748738466257796720897771067532917839905530785154497026529715701855495478647331729478501851698285146480664255166316835273083270403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanH0) - ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanP6) / (13 : Rat))) = N3.frac (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((879170175747379909847906498883459562761900434270072127227479395441498698258717199601556833478414502620369348970236933795350665134187319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (82392275850353748738466257796720897771067532917839905530785154497026529715701855495478647331729478501851698285146480664255166316835273083270403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13817069828850090333353812081388529871943789246381572241891591604130830346208291131601189179191693638405895902542642058052441582226905904981990357641810344314267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanH0) + ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanP6) / (13 : Rat))) = N3.frac (13817069828850090333353812081388529871943789246381572241891591604130830346208291131601189179191693638405895902542642058052441582226905904981990357641810344314267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24630302141 : Int) * 1099511627776 - (98521208563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G031082P06AtanUp - q11EdgeS001G031082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13817069828850090333353812081388529871943789246381572241891591604130830346208291131601189179191693638405895902542642058052441582226905904981990357641810344314267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanH0) + ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P06AtanUp - q11EdgeS001G031082P06AtanDown)) = N3.frac (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P06AtanSeries.lo = N3.frac (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_454a0248bf21b095
  have hBridge52 : q11EdgeS001G031082P06AtanSeries.hi = N3.frac (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72cca2241fc9640e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanH0) - ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanP6) / (13 : Rat))) = q11EdgeS001G031082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanH0) + ((q11EdgeS001G031082P06AtanDown * q11EdgeS001G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P06AtanUp - q11EdgeS001G031082P06AtanDown)) = q11EdgeS001G031082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_efc3aa51afcea221 : q11EdgeS001G031082P06AtanShifted.lo = N3.frac (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdb0b156d07903ee : q11EdgeS001G031082P06AtanShifted.hi = N3.frac (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanShifted_exact : atanS q11EdgeS001G031082P06AtanReduced = q11EdgeS001G031082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P06AtanReduced q11EdgeS001G031082P06AtanRatio q11EdgeS001G031082P06AtanIndex q11EdgeS001G031082P06AtanSeries q11EdgeS001G031082P06AtanShifted
    q11EdgeS001G031082P06AtanIndex_exact q11EdgeS001G031082P06AtanRatio_exact q11EdgeS001G031082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P06AtanSeries.lo = N3.frac (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_454a0248bf21b095
  have hBridge5 : q11EdgeS001G031082P06AtanSeries.hi = N3.frac (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72cca2241fc9640e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P06AtanSeries.lo) = N3.frac (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P06AtanSeries.hi) = N3.frac (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P06AtanShifted.lo = N3.frac (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efc3aa51afcea221
  have hBridge17 : q11EdgeS001G031082P06AtanShifted.hi = N3.frac (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdb0b156d07903ee
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P06AtanSeries.lo) = q11EdgeS001G031082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P06AtanSeries.hi) = q11EdgeS001G031082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4813d7e0f650b456 : q11EdgeS001G031082P06AtanPositive.lo = N3.frac (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef7ed7f5dcd1f5bb : q11EdgeS001G031082P06AtanPositive.hi = N3.frac (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P06AtanPositive_exact : atanP q11EdgeS001G031082P06AtanMagnitude = q11EdgeS001G031082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P06AtanMagnitude q11EdgeS001G031082P06AtanReduced q11EdgeS001G031082P06AtanShifted q11EdgeS001G031082P06AtanPositive
    q11EdgeS001G031082P06AtanReduced_exact q11EdgeS001G031082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P06AtanMagnitude = N3.frac (93528929029312481803) (8380614530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt7 : (1 : Int) * 8380614530000000000 < (93528929029312481803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85148314499312481802 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P06AtanShifted.lo = N3.frac (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efc3aa51afcea221
  have hBridge24 : q11EdgeS001G031082P06AtanShifted.hi = N3.frac (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdb0b156d07903ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13817069828990709496802795951451113919159822422624017845227935229621281071454616001576325521550012826818390898383536462164805343555231359046463898453432185292187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P06AtanShifted.hi) = N3.frac (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13817069828849519354882169129909772300777257970560018743888470973585502005087626737750259365333109971379887017256624225783325517115902616679414689199343280421477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P06AtanShifted.lo) = N3.frac (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P06AtanPositive.lo = N3.frac (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4813d7e0f650b456
  have hBridge46 : q11EdgeS001G031082P06AtanPositive.hi = N3.frac (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef7ed7f5dcd1f5bb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P06AtanShifted.hi) = q11EdgeS001G031082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P06AtanShifted.lo) = q11EdgeS001G031082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P06AtanValue_exact : atanI q11EdgeS001G031082P06AtanArgument = q11EdgeS001G031082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P06AtanArgument q11EdgeS001G031082P06AtanMagnitude q11EdgeS001G031082P06AtanPositive q11EdgeS001G031082P06AtanValue
    q11EdgeS001G031082P06AtanMagnitude_exact q11EdgeS001G031082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P06AtanArgument = N3.frac (93528929029312481803) (8380614530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt7 : (0 : Int) * 8380614530000000000 ≤ (93528929029312481803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93528929029312481803 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P06AtanPositive.lo = N3.frac (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4813d7e0f650b456
  have hBridge10 : q11EdgeS001G031082P06AtanPositive.hi = N3.frac (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef7ed7f5dcd1f5bb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1628850029226 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 381326829823151276456957366069722229449485510193861701826678014453849639573280693671343138001584907891913491574849697194686406996034579629506942098607847360112748749737951232 rfl
  have hInt13 : (4368734903214096656639681998593802768794489803321663291519345420458018893799002861009233291256018790586596403056940300008357997031093770173826762191945061710544613493548343057 : Int) * 1099511627776 < ((1628850029226 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2567670768830482934237925231802261846782487309086335367018819179063957297607690612822994888174822147285320322155669170777517419426153570972236728406660991039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P06AtanPositive.lo) = N3.frac (1628850029226) 1099511627776 := root129_rdn_cert (1628850029226 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1628850029228 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 393301132473066616268613830036112777263915351259106603233429005874568169969950209310681372192565782289323274188717632550349985365259569441653080226842273465878453218101428223 rfl
  have hInt17 : (4368734903216789644896016090696669893445654120563342530697415842416430435676414193714227457400528514204305670266201246042863089791292399181028044867262959419858072751836405999 : Int) * 1099511627776 ≤ (1628850029228 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2555696466180567594426268767835871298968057468021090465612068187643238767211021097183656653983841272887910539541801235421853841056928581160090590278426564934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G031082P06AtanPositive.hi) = N3.frac (1628850029228) 1099511627776 := root129_rup_cert (1628850029228 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P06AtanValue.lo = N3.frac (814425014613) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G031082P06AtanValue.hi = N3.frac (407212507307) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628850029226 : Int) * 549755813888 = (814425014613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P06AtanPositive.lo) = q11EdgeS001G031082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628850029228 : Int) * 274877906944 = (407212507307 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P06AtanPositive.hi) = q11EdgeS001G031082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P06 : EV := ⟨⟨((-811556831881 : Rat) / 1099511627776), ((-405778415939 : Rat) / 549755813888)⟩, ⟨((746689896953 : Rat) / 2199023255552), ((746689896955 : Rat) / 2199023255552)⟩, ⟨((814425014613 : Rat) / 549755813888), ((407212507307 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G031082P06AtU_exact : edge q11EdgeS001G031082P06U q11EdgeS001G031082Y = q11EdgeS001G031082P06 := by
  refine q11Edge082_exact q11EdgeS001G031082P06U q11EdgeS001G031082Y q11EdgeS001G031082P06LogArgument q11EdgeS001G031082P06AtanArgument q11EdgeS001G031082P06LogValue q11EdgeS001G031082P06AtanValue q11EdgeS001G031082P06
    q11EdgeS001G031082P06LogArgument_exact q11EdgeS001G031082P06AtanArgument_exact q11EdgeS001G031082P06LogValue_exact q11EdgeS001G031082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P06U = N3.frac (280586787087937445409) (200602689021094205000) := rfl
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
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (280586787087937445409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280586787087937445409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P06LogValue.lo = N3.frac (746689896953) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G031082P06LogValue.hi = N3.frac (746689896955) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746689896953 : Int) * (2199023255552 : Int) = (746689896953 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.lo) = N3.frac (746689896953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746689896955 : Int) * (2199023255552 : Int) = (746689896955 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.hi) = N3.frac (746689896955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P06AtanValue.lo = N3.frac (814425014613) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G031082P06AtanValue.hi = N3.frac (407212507307) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746689896953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452333358599 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1452333358599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (280586787087937445409 : Int) * (-1452333358599 : Int) * (441129978283652026680381276160000 : Int) = (-407505550869926716850469183221991 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.lo) - (1 : Rat))) = N3.frac (-407505550869926716850469183221991) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (814425014613 : Int) * (172316397767051572922023936 : Int) = (31993978645599234969796875 : Int) * 40120537804218841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P06AtanValue.lo) = N3.frac (31993978645599234969796875) (172316397767051572922023936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-407505550869926716850469183221991 : Int) * 172316397767051572922023936 + (31993978645599234969796875 : Int) * 441129978283652026680381276160000) * (441129978283652026680381276160000 : Int) = (-325600965537192675327789183221991 : Int) * 441129978283652026680381276160000 * 172316397767051572922023936 := rfl
  have hBridge57 : ((q11EdgeS001G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P06AtanValue.lo)) = N3.frac (-325600965537192675327789183221991) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746689896955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452333358597 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1452333358597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (280586787087937445409 : Int) * (-1452333358597 : Int) * (441129978283652026680381276160000 : Int) = (-407505550869365543276293308331173 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.hi) - (1 : Rat))) = N3.frac (-407505550869365543276293308331173) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86158198883525786461011968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (407212507307 : Int) * (86158198883525786461011968 : Int) = (15996989322819259550203125 : Int) * 40120537804218841 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P06AtanValue.hi) = N3.frac (15996989322819259550203125) (86158198883525786461011968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86158198883525786461011968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-407505550869365543276293308331173 : Int) * 86158198883525786461011968 + (15996989322819259550203125 : Int) * 441129978283652026680381276160000) * (441129978283652026680381276160000 : Int) = (-325600965536530934379253308331173 : Int) * 441129978283652026680381276160000 * 86158198883525786461011968 := rfl
  have hBridge77 : ((q11EdgeS001G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P06AtanValue.hi)) = N3.frac (-325600965536530934379253308331173) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441129978283652026680381276160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-811556831881 : Int) * 441129978283652026680381276160000 ≤ (-325600965537192675327789183221991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378972028353354645784520487337984 rfl
  have hInt80 : (-325600965537192675327789183221991 : Int) * 1099511627776 < ((-811556831881 : Int)+1) * 441129978283652026680381276160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62157949930297380895860788822015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P06AtanValue.lo))) = N3.frac (-811556831881) 1099511627776 := root129_rdn_cert (-811556831881 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441129978283652026680381276160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-811556831878 : Int)-1) * 441129978283652026680381276160000 < (-325600965536530934379253308331173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224303939276764637559343391178751 rfl
  have hInt84 : (-325600965536530934379253308331173 : Int) * 1099511627776 ≤ (-811556831878 : Int) * 441129978283652026680381276160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216826039006887389121037884981248 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P06AtanValue.hi))) = N3.frac (-811556831878) 1099511627776 := root129_rup_cert (-811556831878 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P06.g.lo = N3.frac (-811556831881) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-811556831881 : Int) * 1099511627776 = (-811556831881 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P06AtanValue.lo))) = q11EdgeS001G031082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P06.g.hi = N3.frac (-405778415939) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-811556831878 : Int) * 549755813888 = (-405778415939 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P06AtanValue.hi))) = q11EdgeS001G031082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P06.l.lo = N3.frac (746689896953) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746689896953 : Int) * 2199023255552 = (746689896953 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.lo) = q11EdgeS001G031082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P06.l.hi = N3.frac (746689896955) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746689896955 : Int) * 2199023255552 = (746689896955 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P06LogValue.hi) = q11EdgeS001G031082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P06.a.lo = N3.frac (814425014613) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (814425014613 : Int) * 549755813888 = (814425014613 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G031082P06AtanValue.lo = q11EdgeS001G031082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P06.a.hi = N3.frac (407212507307) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (407212507307 : Int) * 274877906944 = (407212507307 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G031082P06AtanValue.hi = q11EdgeS001G031082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P06_exact : edge (q11EdgeS001G031082X - pinnedEdge 6) q11EdgeS001G031082Y = q11EdgeS001G031082P06 := by
  rw [q11EdgeS001G031082P06U_exact]
  exact q11EdgeS001G031082P06AtU_exact

end Li2Lean.P0.Q11Data
end
