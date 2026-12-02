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
def q11EdgeS001G031082F00U : Rat := ((581490820619578752909 : Rat) / 200602689021094205000)
def q11EdgeS001G031082F00LogArgument : Rat := ((338763686763935138639241421816271675962281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082F00AtanArgument : Rat := ((193830273539859584303 : Rat) / 8380614530000000000)
theorem q11EdgeS001G031082F00U_exact : q11EdgeS001G031082X + frequencyEdge 0 = q11EdgeS001G031082F00U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 2 + (1 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (581490820619578752909 : Int) * 200602689021094205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G031082X + frequencyEdge 0) = N3.frac (581490820619578752909) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082F00U = N3.frac (581490820619578752909) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581490820619578752909 : Int) * 200602689021094205000 = (581490820619578752909 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X + frequencyEdge 0) = q11EdgeS001G031082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082F00LogArgument_exact : q11EdgeS001G031082F00U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082F00LogArgument := by
  have hBridge1 : q11EdgeS001G031082F00U = N3.frac (581490820619578752909) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581490820619578752909 : Int) * (581490820619578752909 : Int) * (40241438842493829491079455484582025000000 : Int) = (338131574464831114551141421816271675962281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082F00U * q11EdgeS001G031082F00U) = N3.frac (338131574464831114551141421816271675962281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00U ^ 2) = (q11EdgeS001G031082F00U * q11EdgeS001G031082F00U) := pow_two q11EdgeS001G031082F00U
  have hBridge8 : (q11EdgeS001G031082F00U ^ 2) = N3.frac (338131574464831114551141421816271675962281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((338131574464831114551141421816271675962281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (338763686763935138639241421816271675962281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082F00U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (338763686763935138639241421816271675962281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082F00LogArgument = N3.frac (338763686763935138639241421816271675962281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338763686763935138639241421816271675962281 : Int) * 40241438842493829491079455484582025000000 = (338763686763935138639241421816271675962281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082F00U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082F00AtanArgument_exact : q11EdgeS001G031082F00U / q11EdgeS001G031082Y = q11EdgeS001G031082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G031082F00U = N3.frac (581490820619578752909) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581490820619578752909 : Int) * 40120537804218841 * (8380614530000000000 : Int) = (193830273539859584303 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082F00U / q11EdgeS001G031082Y) = N3.frac (193830273539859584303) (8380614530000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082F00AtanArgument = N3.frac (193830273539859584303) (8380614530000000000) := rfl
  have hInt10 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193830273539859584303 : Int) * 8380614530000000000 = (193830273539859584303 : Int) * 8380614530000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082F00U / q11EdgeS001G031082Y) = q11EdgeS001G031082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082F00LogK : Int := 3
def q11EdgeS001G031082F00LogDown : Rat := ((1156999548783 : Rat) / 1099511627776)
def q11EdgeS001G031082F00LogUp : Rat := ((72312471799 : Rat) / 68719476736)
def q11EdgeS001G031082F00LogY : Rat := ((57487921007 : Rat) / 2256511176559)
theorem q11EdgeS001G031082F00LogK_exact : logRed q11EdgeS001G031082F00LogArgument = q11EdgeS001G031082F00LogK := by
  have hBridge1 : q11EdgeS001G031082F00LogArgument = N3.frac (338763686763935138639241421816271675962281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18510542806079508266713021039193022755879 : Int) * 338763686763935138639241421816271675962281 + (155826926306806124381137015754470152465115 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082F00LogArgument.num = (338763686763935138639241421816271675962281 : Int) ∧ q11EdgeS001G031082F00LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (-18510542806079508266713021039193022755879) (155826926306806124381137015754470152465115) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 338763686763935138639241421816271675962281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (338763686763935138639241421816271675962281 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 338763686763935138639241421816271675962281 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (321931510739950635928635643876656200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338763686763935138639241421816271675962281 : Int) * 1 * (321931510739950635928635643876656200000000 : Int) = (338763686763935138639241421816271675962281 : Int) * 40241438842493829491079455484582025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082F00LogArgument / pow2z (3 : Int)) = N3.frac (338763686763935138639241421816271675962281) (321931510739950635928635643876656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (321931510739950635928635643876656200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321931510739950635928635643876656199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (338763686763935138639241421816271675962281 : Int) * 3 ≤ (4 : Int) * 321931510739950635928635643876656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271434982667997127796818310057809772113157 rfl
  have hBridge42 : (q11EdgeS001G031082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (321931510739950635928635643876656200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321931510739950635928635643876656199999999 rfl
  have hInt45 : (2 : Int) * 321931510739950635928635643876656200000000 ≤ (338763686763935138639241421816271675962281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372428038811904144060452977695502627886843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G031082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 338763686763935138639241421816271675962281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G031082F00LogDown_exact : rdn (q11EdgeS001G031082F00LogArgument / pow2z q11EdgeS001G031082F00LogK) = q11EdgeS001G031082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogArgument = N3.frac (338763686763935138639241421816271675962281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321931510739950635928635643876656200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338763686763935138639241421816271675962281 : Int) * 1 * (321931510739950635928635643876656200000000 : Int) = (338763686763935138639241421816271675962281 : Int) * 40241438842493829491079455484582025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F00LogArgument / pow2z q11EdgeS001G031082F00LogK) = N3.frac (338763686763935138639241421816271675962281) (321931510739950635928635643876656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (321931510739950635928635643876656200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156999548783 : Int) * 321931510739950635928635643876656200000000 ≤ (338763686763935138639241421816271675962281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60905915391221176951608533911788887917056 rfl
  have hInt18 : (338763686763935138639241421816271675962281 : Int) * 1099511627776 < ((1156999548783 : Int)+1) * 321931510739950635928635643876656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261025595348729458977027109964867312082943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082F00LogArgument / pow2z q11EdgeS001G031082F00LogK)) = N3.frac (1156999548783) 1099511627776 := root129_rdn_cert (1156999548783 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F00LogDown = N3.frac (1156999548783) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156999548783 : Int) * 1099511627776 = (1156999548783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082F00LogArgument / pow2z q11EdgeS001G031082F00LogK)) = q11EdgeS001G031082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F00LogUp_exact : rup (q11EdgeS001G031082F00LogArgument / pow2z q11EdgeS001G031082F00LogK) = q11EdgeS001G031082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogArgument = N3.frac (338763686763935138639241421816271675962281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321931510739950635928635643876656200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338763686763935138639241421816271675962281 : Int) * 1 * (321931510739950635928635643876656200000000 : Int) = (338763686763935138639241421816271675962281 : Int) * 40241438842493829491079455484582025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F00LogArgument / pow2z q11EdgeS001G031082F00LogK) = N3.frac (338763686763935138639241421816271675962281) (321931510739950635928635643876656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (321931510739950635928635643876656200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156999548784 : Int)-1) * 321931510739950635928635643876656200000000 < (338763686763935138639241421816271675962281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60905915391221176951608533911788887917055 rfl
  have hInt18 : (338763686763935138639241421816271675962281 : Int) * 1099511627776 ≤ (1156999548784 : Int) * 321931510739950635928635643876656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261025595348729458977027109964867312082944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082F00LogArgument / pow2z q11EdgeS001G031082F00LogK)) = N3.frac (1156999548784) 1099511627776 := root129_rup_cert (1156999548784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F00LogUp = N3.frac (72312471799) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156999548784 : Int) * 68719476736 = (72312471799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082F00LogArgument / pow2z q11EdgeS001G031082F00LogK)) = q11EdgeS001G031082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F00LogY_exact : logCoordinate q11EdgeS001G031082F00LogDown = q11EdgeS001G031082F00LogY := by
  have hBridge1 : q11EdgeS001G031082F00LogDown = N3.frac (1156999548783) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1156999548783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57487921007 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082F00LogDown - (1 : Rat)) = N3.frac (57487921007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1156999548783 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256511176559 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082F00LogDown + (1 : Rat)) = N3.frac (2256511176559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57487921007 : Int) * 1099511627776 * (2256511176559 : Int) = (57487921007 : Int) * 1099511627776 * (2256511176559 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082F00LogDown - (1 : Rat)) / (q11EdgeS001G031082F00LogDown + (1 : Rat))) = N3.frac (57487921007) (2256511176559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082F00LogDown = ((q11EdgeS001G031082F00LogDown - (1 : Rat)) / (q11EdgeS001G031082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082F00LogDown = N3.frac (57487921007) (2256511176559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt23 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57487921007 : Int) * 2256511176559 = (57487921007 : Int) * 2256511176559 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082F00LogDown = q11EdgeS001G031082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082F00LogH0 : Rat := ((1078398882594925807800828481177017635886920781620113098219507606682980455526678100251699303086499072946059690806634105612940868 : Rat) / 1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315)
def q11EdgeS001G031082F00LogH1 : Rat := ((70608727270172186527297454889921287195058792513533980781366916566799329257846788848950787138163308297 : Rat) / 211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115)
def q11EdgeS001G031082F00LogH2 : Rat := ((8320834424341958638093396317954182801329121129310165089635049358976994827808 : Rat) / 41584883331916414323629416198636039755789971392181098158238187866328241261915)
def q11EdgeS001G031082F00LogH3 : Rat := ((233459615193814630745705178134929383843576567853165 : Rat) / 1633392304680241137127328346178427869262925489055743)
def q11EdgeS001G031082F00LogH4 : Rat := ((5094546667167988257175612 : Rat) / 45826584209421142239724329)
def q11EdgeS001G031082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F00LogP1 : Rat := ((3304861061707071894049 : Rat) / 5091842689935682471080481)
def q11EdgeS001G031082F00LogP2 : Rat := ((10922106637187594461440066115332040281614401 : Rat) / 25926861979051446621068703907594093162903579191361)
def q11EdgeS001G031082F00LogP3 : Rat := ((36096044937053650114833926964202924656654519482196118866544599649 : Rat) / 132015502641004489916283860948050919859650702832320946534089485289930924641)
def q11EdgeS001G031082F00LogP4 : Rat := ((119292413394097303193753165073936757689757810524941790109483083500858800722750850588801 : Rat) / 672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321)
def q11EdgeS001G031082F00LogP5 : Rat := ((394244851983215337254386450544168843719289924909035112040427427988384629495054996860703441629210329937945249 : Rat) / 3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401)
def q11EdgeS001G031082F00LogP6 : Rat := ((1302924460097796447880844154318911211136943418462536713746975305258663868876396025127403692418782951082136462123468344845690923201 : Rat) / 17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881)
theorem q11EdgeS001G031082F00LogH6_exact : hsum (q11EdgeS001G031082F00LogY ^ 2) 6 0 = q11EdgeS001G031082F00LogH6 := by
  have hBridge1 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt2 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge6 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge8 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082F00LogH5_exact : hsum (q11EdgeS001G031082F00LogY ^ 2) 5 1 = q11EdgeS001G031082F00LogH5 := by
  have hBridge1 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt2 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge6 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge8 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3304861061707071894049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5091842689935682471080481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH6)) = q11EdgeS001G031082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 5 0 q11EdgeS001G031082F00LogH6 q11EdgeS001G031082F00LogH5 q11EdgeS001G031082F00LogH6_exact hBridge32
theorem q11EdgeS001G031082F00LogH4_exact : hsum (q11EdgeS001G031082F00LogY ^ 2) 4 2 = q11EdgeS001G031082F00LogH4 := by
  have hBridge1 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt2 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge6 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge8 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogH4 = N3.frac (5094546667167988257175612) (45826584209421142239724329) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3304861061707071894049 : Int) * (1 : Int) * (5091842689935682471080481 : Int) = (300441914700642899459 : Int) * 5091842689935682471080481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH5) = N3.frac (300441914700642899459) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45826584209421142239724329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5091842689935682471080481 + (300441914700642899459 : Int) * 9) * (45826584209421142239724329 : Int) = (5094546667167988257175612 : Int) * 9 * 5091842689935682471080481 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH5)) = N3.frac (5094546667167988257175612) (45826584209421142239724329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45826584209421142239724329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45826584209421142239724329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5094546667167988257175612 : Int) * 45826584209421142239724329 = (5094546667167988257175612 : Int) * 45826584209421142239724329 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH5)) = q11EdgeS001G031082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 4 1 q11EdgeS001G031082F00LogH5 q11EdgeS001G031082F00LogH4 q11EdgeS001G031082F00LogH5_exact hBridge32
theorem q11EdgeS001G031082F00LogH3_exact : hsum (q11EdgeS001G031082F00LogY ^ 2) 3 3 = q11EdgeS001G031082F00LogH3 := by
  have hBridge1 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt2 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge6 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge8 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogH3 = N3.frac (233459615193814630745705178134929383843576567853165) (1633392304680241137127328346178427869262925489055743) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F00LogH4 = N3.frac (5094546667167988257175612) (45826584209421142239724329) := rfl
  have hInt19 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45826584209421142239724329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233341757811463019589618335168346838466132212722249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3304861061707071894049 : Int) * (5094546667167988257175612 : Int) * (233341757811463019589618335168346838466132212722249 : Int) = (16836768907373022298120423797506482492050732988 : Int) * 5091842689935682471080481 * 45826584209421142239724329 := rfl
  have hBridge23 : ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH4) = N3.frac (16836768907373022298120423797506482492050732988) (233341757811463019589618335168346838466132212722249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233341757811463019589618335168346838466132212722249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1633392304680241137127328346178427869262925489055743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233341757811463019589618335168346838466132212722249 + (16836768907373022298120423797506482492050732988 : Int) * 7) * (1633392304680241137127328346178427869262925489055743 : Int) = (233459615193814630745705178134929383843576567853165 : Int) * 7 * 233341757811463019589618335168346838466132212722249 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH4)) = N3.frac (233459615193814630745705178134929383843576567853165) (1633392304680241137127328346178427869262925489055743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1633392304680241137127328346178427869262925489055743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1633392304680241137127328346178427869262925489055743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233459615193814630745705178134929383843576567853165 : Int) * 1633392304680241137127328346178427869262925489055743 = (233459615193814630745705178134929383843576567853165 : Int) * 1633392304680241137127328346178427869262925489055743 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH4)) = q11EdgeS001G031082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 3 2 q11EdgeS001G031082F00LogH4 q11EdgeS001G031082F00LogH3 q11EdgeS001G031082F00LogH4_exact hBridge32
theorem q11EdgeS001G031082F00LogH2_exact : hsum (q11EdgeS001G031082F00LogY ^ 2) 2 4 = q11EdgeS001G031082F00LogH2 := by
  have hBridge1 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt2 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge6 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge8 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogH2 = N3.frac (8320834424341958638093396317954182801329121129310165089635049358976994827808) (41584883331916414323629416198636039755789971392181098158238187866328241261915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F00LogH3 = N3.frac (233459615193814630745705178134929383843576567853165) (1633392304680241137127328346178427869262925489055743) := rfl
  have hInt19 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1633392304680241137127328346178427869262925489055743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8316976666383282864725883239727207951157994278436219631647637573265648252383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3304861061707071894049 : Int) * (233459615193814630745705178134929383843576567853165 : Int) * (8316976666383282864725883239727207951157994278436219631647637573265648252383 : Int) = (771551591735154673502615645394970034225370174789091597482357142269315085 : Int) * 5091842689935682471080481 * 1633392304680241137127328346178427869262925489055743 := rfl
  have hBridge23 : ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH3) = N3.frac (771551591735154673502615645394970034225370174789091597482357142269315085) (8316976666383282864725883239727207951157994278436219631647637573265648252383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8316976666383282864725883239727207951157994278436219631647637573265648252383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41584883331916414323629416198636039755789971392181098158238187866328241261915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8316976666383282864725883239727207951157994278436219631647637573265648252383 + (771551591735154673502615645394970034225370174789091597482357142269315085 : Int) * 5) * (41584883331916414323629416198636039755789971392181098158238187866328241261915 : Int) = (8320834424341958638093396317954182801329121129310165089635049358976994827808 : Int) * 5 * 8316976666383282864725883239727207951157994278436219631647637573265648252383 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH3)) = N3.frac (8320834424341958638093396317954182801329121129310165089635049358976994827808) (41584883331916414323629416198636039755789971392181098158238187866328241261915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41584883331916414323629416198636039755789971392181098158238187866328241261915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41584883331916414323629416198636039755789971392181098158238187866328241261915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8320834424341958638093396317954182801329121129310165089635049358976994827808 : Int) * 41584883331916414323629416198636039755789971392181098158238187866328241261915 = (8320834424341958638093396317954182801329121129310165089635049358976994827808 : Int) * 41584883331916414323629416198636039755789971392181098158238187866328241261915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH3)) = q11EdgeS001G031082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 2 3 q11EdgeS001G031082F00LogH3 q11EdgeS001G031082F00LogH2 q11EdgeS001G031082F00LogH3_exact hBridge32
theorem q11EdgeS001G031082F00LogH1_exact : hsum (q11EdgeS001G031082F00LogY ^ 2) 1 5 = q11EdgeS001G031082F00LogH1 := by
  have hBridge1 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt2 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge6 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge8 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogH1 = N3.frac (70608727270172186527297454889921287195058792513533980781366916566799329257846788848950787138163308297) (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F00LogH2 = N3.frac (8320834424341958638093396317954182801329121129310165089635049358976994827808) (41584883331916414323629416198636039755789971392181098158238187866328241261915) := rfl
  have hInt19 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41584883331916414323629416198636039755789971392181098158238187866328241261915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3304861061707071894049 : Int) * (8320834424341958638093396317954182801329121129310165089635049358976994827808 : Int) * (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 : Int) = (27499201689919517807995046057146668178883578123747272747738333606013213209648526238204279174914592 : Int) * 5091842689935682471080481 * 41584883331916414323629416198636039755789971392181098158238187866328241261915 := rfl
  have hBridge23 : ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH2) = N3.frac (27499201689919517807995046057146668178883578123747272747738333606013213209648526238204279174914592) (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 + (27499201689919517807995046057146668178883578123747272747738333606013213209648526238204279174914592 : Int) * 3) * (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 : Int) = (70608727270172186527297454889921287195058792513533980781366916566799329257846788848950787138163308297 : Int) * 3 * 211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH2)) = N3.frac (70608727270172186527297454889921287195058792513533980781366916566799329257846788848950787138163308297) (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70608727270172186527297454889921287195058792513533980781366916566799329257846788848950787138163308297 : Int) * 211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 = (70608727270172186527297454889921287195058792513533980781366916566799329257846788848950787138163308297 : Int) * 211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH2)) = q11EdgeS001G031082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 1 4 q11EdgeS001G031082F00LogH2 q11EdgeS001G031082F00LogH1 q11EdgeS001G031082F00LogH2_exact hBridge32
theorem q11EdgeS001G031082F00LogH0_exact : hsum (q11EdgeS001G031082F00LogY ^ 2) 0 6 = q11EdgeS001G031082F00LogH0 := by
  have hBridge1 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt2 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge6 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge8 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F00LogH0 = N3.frac (1078398882594925807800828481177017635886920781620113098219507606682980455526678100251699303086499072946059690806634105612940868) (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F00LogH1 = N3.frac (70608727270172186527297454889921287195058792513533980781366916566799329257846788848950787138163308297) (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115) := rfl
  have hInt19 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3304861061707071894049 : Int) * (70608727270172186527297454889921287195058792513533980781366916566799329257846788848950787138163308297 : Int) * (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 : Int) = (233352033371886332546604097500320834676181496321191079521117250172854779329289639338834977605095750277864081765635706624553 : Int) * 5091842689935682471080481 * 211743684205446801028468379531592421580639726806230700525857534699579948133911420968137748576965181115 := rfl
  have hBridge23 : ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH1) = N3.frac (233352033371886332546604097500320834676181496321191079521117250172854779329289639338834977605095750277864081765635706624553) (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 + (233352033371886332546604097500320834676181496321191079521117250172854779329289639338834977605095750277864081765635706624553 : Int) * 1) * (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 : Int) = (1078398882594925807800828481177017635886920781620113098219507606682980455526678100251699303086499072946059690806634105612940868 : Int) * 1 * 1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH1)) = N3.frac (1078398882594925807800828481177017635886920781620113098219507606682980455526678100251699303086499072946059690806634105612940868) (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1078398882594925807800828481177017635886920781620113098219507606682980455526678100251699303086499072946059690806634105612940868 : Int) * 1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 = (1078398882594925807800828481177017635886920781620113098219507606682980455526678100251699303086499072946059690806634105612940868 : Int) * 1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F00LogY ^ 2) * q11EdgeS001G031082F00LogH1)) = q11EdgeS001G031082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 0 5 q11EdgeS001G031082F00LogH1 q11EdgeS001G031082F00LogH0 q11EdgeS001G031082F00LogH1_exact hBridge32
theorem q11EdgeS001G031082F00LogP0_exact : (q11EdgeS001G031082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F00LogP0 := by
  have hBridge1 : q11EdgeS001G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082F00LogP1_exact : (q11EdgeS001G031082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F00LogP1 := by
  have hBridge1 : q11EdgeS001G031082F00LogP1 = N3.frac (3304861061707071894049) (5091842689935682471080481) := rfl
  have hBridge2 : q11EdgeS001G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt4 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge8 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge10 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3304861061707071894049 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 1 * 5091842689935682471080481 := rfl
  have hBridge15 : (q11EdgeS001G031082F00LogP0 * (q11EdgeS001G031082F00LogY ^ 2)) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3304861061707071894049 : Int) * 5091842689935682471080481 = (3304861061707071894049 : Int) * 5091842689935682471080481 := rfl
  have hBridge19 : (q11EdgeS001G031082F00LogP0 * (q11EdgeS001G031082F00LogY ^ 2)) = q11EdgeS001G031082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 0 q11EdgeS001G031082F00LogP0 q11EdgeS001G031082F00LogP1 q11EdgeS001G031082F00LogP0_exact hBridge19
theorem q11EdgeS001G031082F00LogP2_exact : (q11EdgeS001G031082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F00LogP2 := by
  have hBridge1 : q11EdgeS001G031082F00LogP2 = N3.frac (10922106637187594461440066115332040281614401) (25926861979051446621068703907594093162903579191361) := rfl
  have hBridge2 : q11EdgeS001G031082F00LogP1 = N3.frac (3304861061707071894049) (5091842689935682471080481) := rfl
  have hBridge3 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt4 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge8 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge10 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge9.trans hBridge8
  have hInt11 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25926861979051446621068703907594093162903579191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3304861061707071894049 : Int) * (3304861061707071894049 : Int) * (25926861979051446621068703907594093162903579191361 : Int) = (10922106637187594461440066115332040281614401 : Int) * 5091842689935682471080481 * 5091842689935682471080481 := rfl
  have hBridge15 : (q11EdgeS001G031082F00LogP1 * (q11EdgeS001G031082F00LogY ^ 2)) = N3.frac (10922106637187594461440066115332040281614401) (25926861979051446621068703907594093162903579191361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25926861979051446621068703907594093162903579191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25926861979051446621068703907594093162903579191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10922106637187594461440066115332040281614401 : Int) * 25926861979051446621068703907594093162903579191361 = (10922106637187594461440066115332040281614401 : Int) * 25926861979051446621068703907594093162903579191361 := rfl
  have hBridge19 : (q11EdgeS001G031082F00LogP1 * (q11EdgeS001G031082F00LogY ^ 2)) = q11EdgeS001G031082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 1 q11EdgeS001G031082F00LogP1 q11EdgeS001G031082F00LogP2 q11EdgeS001G031082F00LogP1_exact hBridge19
theorem q11EdgeS001G031082F00LogP3_exact : (q11EdgeS001G031082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F00LogP3 := by
  have hBridge1 : q11EdgeS001G031082F00LogP3 = N3.frac (36096044937053650114833926964202924656654519482196118866544599649) (132015502641004489916283860948050919859650702832320946534089485289930924641) := rfl
  have hBridge2 : q11EdgeS001G031082F00LogP2 = N3.frac (10922106637187594461440066115332040281614401) (25926861979051446621068703907594093162903579191361) := rfl
  have hBridge3 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt4 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge8 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge10 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge9.trans hBridge8
  have hInt11 : (25926861979051446621068703907594093162903579191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132015502641004489916283860948050919859650702832320946534089485289930924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10922106637187594461440066115332040281614401 : Int) * (3304861061707071894049 : Int) * (132015502641004489916283860948050919859650702832320946534089485289930924641 : Int) = (36096044937053650114833926964202924656654519482196118866544599649 : Int) * 25926861979051446621068703907594093162903579191361 * 5091842689935682471080481 := rfl
  have hBridge15 : (q11EdgeS001G031082F00LogP2 * (q11EdgeS001G031082F00LogY ^ 2)) = N3.frac (36096044937053650114833926964202924656654519482196118866544599649) (132015502641004489916283860948050919859650702832320946534089485289930924641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132015502641004489916283860948050919859650702832320946534089485289930924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132015502641004489916283860948050919859650702832320946534089485289930924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36096044937053650114833926964202924656654519482196118866544599649 : Int) * 132015502641004489916283860948050919859650702832320946534089485289930924641 = (36096044937053650114833926964202924656654519482196118866544599649 : Int) * 132015502641004489916283860948050919859650702832320946534089485289930924641 := rfl
  have hBridge19 : (q11EdgeS001G031082F00LogP2 * (q11EdgeS001G031082F00LogY ^ 2)) = q11EdgeS001G031082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 2 q11EdgeS001G031082F00LogP2 q11EdgeS001G031082F00LogP3 q11EdgeS001G031082F00LogP2_exact hBridge19
theorem q11EdgeS001G031082F00LogP4_exact : (q11EdgeS001G031082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F00LogP4 := by
  have hBridge1 : q11EdgeS001G031082F00LogP4 = N3.frac (119292413394097303193753165073936757689757810524941790109483083500858800722750850588801) (672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321) := rfl
  have hBridge2 : q11EdgeS001G031082F00LogP3 = N3.frac (36096044937053650114833926964202924656654519482196118866544599649) (132015502641004489916283860948050919859650702832320946534089485289930924641) := rfl
  have hBridge3 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt4 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge8 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge10 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge9.trans hBridge8
  have hInt11 : (132015502641004489916283860948050919859650702832320946534089485289930924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36096044937053650114833926964202924656654519482196118866544599649 : Int) * (3304861061707071894049 : Int) * (672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321 : Int) = (119292413394097303193753165073936757689757810524941790109483083500858800722750850588801 : Int) * 132015502641004489916283860948050919859650702832320946534089485289930924641 * 5091842689935682471080481 := rfl
  have hBridge15 : (q11EdgeS001G031082F00LogP3 * (q11EdgeS001G031082F00LogY ^ 2)) = N3.frac (119292413394097303193753165073936757689757810524941790109483083500858800722750850588801) (672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119292413394097303193753165073936757689757810524941790109483083500858800722750850588801 : Int) * 672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321 = (119292413394097303193753165073936757689757810524941790109483083500858800722750850588801 : Int) * 672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321 := rfl
  have hBridge19 : (q11EdgeS001G031082F00LogP3 * (q11EdgeS001G031082F00LogY ^ 2)) = q11EdgeS001G031082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 3 q11EdgeS001G031082F00LogP3 q11EdgeS001G031082F00LogP4 q11EdgeS001G031082F00LogP3_exact hBridge19
theorem q11EdgeS001G031082F00LogP5_exact : (q11EdgeS001G031082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F00LogP5 := by
  have hBridge1 : q11EdgeS001G031082F00LogP5 = N3.frac (394244851983215337254386450544168843719289924909035112040427427988384629495054996860703441629210329937945249) (3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401) := rfl
  have hBridge2 : q11EdgeS001G031082F00LogP4 = N3.frac (119292413394097303193753165073936757689757810524941790109483083500858800722750850588801) (672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321) := rfl
  have hBridge3 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt4 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge8 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge10 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge9.trans hBridge8
  have hInt11 : (672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119292413394097303193753165073936757689757810524941790109483083500858800722750850588801 : Int) * (3304861061707071894049 : Int) * (3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401 : Int) = (394244851983215337254386450544168843719289924909035112040427427988384629495054996860703441629210329937945249 : Int) * 672202172080783495328471046132039433589332466051526033415420745078031581377496574502024598657032321 * 5091842689935682471080481 := rfl
  have hBridge15 : (q11EdgeS001G031082F00LogP4 * (q11EdgeS001G031082F00LogY ^ 2)) = N3.frac (394244851983215337254386450544168843719289924909035112040427427988384629495054996860703441629210329937945249) (3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (394244851983215337254386450544168843719289924909035112040427427988384629495054996860703441629210329937945249 : Int) * 3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401 = (394244851983215337254386450544168843719289924909035112040427427988384629495054996860703441629210329937945249 : Int) * 3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401 := rfl
  have hBridge19 : (q11EdgeS001G031082F00LogP4 * (q11EdgeS001G031082F00LogY ^ 2)) = q11EdgeS001G031082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 4 q11EdgeS001G031082F00LogP4 q11EdgeS001G031082F00LogP5 q11EdgeS001G031082F00LogP4_exact hBridge19
theorem q11EdgeS001G031082F00LogP6_exact : (q11EdgeS001G031082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F00LogP6 := by
  have hBridge1 : q11EdgeS001G031082F00LogP6 = N3.frac (1302924460097796447880844154318911211136943418462536713746975305258663868876396025127403692418782951082136462123468344845690923201) (17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881) := rfl
  have hBridge2 : q11EdgeS001G031082F00LogP5 = N3.frac (394244851983215337254386450544168843719289924909035112040427427988384629495054996860703441629210329937945249) (3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401) := rfl
  have hBridge3 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hInt4 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge8 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge10 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge9.trans hBridge8
  have hInt11 : (3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394244851983215337254386450544168843719289924909035112040427427988384629495054996860703441629210329937945249 : Int) * (3304861061707071894049 : Int) * (17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881 : Int) = (1302924460097796447880844154318911211136943418462536713746975305258663868876396025127403692418782951082136462123468344845690923201 : Int) * 3422747716068425147518355165331801000165855873408863197269798379151770161102694636864636406694901514907243894364661809226401 * 5091842689935682471080481 := rfl
  have hBridge15 : (q11EdgeS001G031082F00LogP5 * (q11EdgeS001G031082F00LogY ^ 2)) = N3.frac (1302924460097796447880844154318911211136943418462536713746975305258663868876396025127403692418782951082136462123468344845690923201) (17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1302924460097796447880844154318911211136943418462536713746975305258663868876396025127403692418782951082136462123468344845690923201 : Int) * 17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881 = (1302924460097796447880844154318911211136943418462536713746975305258663868876396025127403692418782951082136462123468344845690923201 : Int) * 17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881 := rfl
  have hBridge19 : (q11EdgeS001G031082F00LogP5 * (q11EdgeS001G031082F00LogY ^ 2)) = q11EdgeS001G031082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00LogY ^ 2) 5 q11EdgeS001G031082F00LogP5 q11EdgeS001G031082F00LogP6 q11EdgeS001G031082F00LogP5_exact hBridge19
def q11EdgeS001G031082F00LogPositive : QI := ⟨((2342405611907 : Rat) / 1099511627776), ((2342405611909 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082F00LogPositive_exact : logPos q11EdgeS001G031082F00LogArgument q11EdgeS001G031082F00LogK = q11EdgeS001G031082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082F00LogArgument q11EdgeS001G031082F00LogK q11EdgeS001G031082F00LogDown q11EdgeS001G031082F00LogUp q11EdgeS001G031082F00LogY q11EdgeS001G031082F00LogH0 q11EdgeS001G031082F00LogP6 q11EdgeS001G031082F00LogPositive
    q11EdgeS001G031082F00LogDown_exact q11EdgeS001G031082F00LogUp_exact q11EdgeS001G031082F00LogY_exact q11EdgeS001G031082F00LogH0_exact q11EdgeS001G031082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F00LogDown = N3.frac (1156999548783) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082F00LogUp = N3.frac (72312471799) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G031082F00LogY = N3.frac (57487921007) (2256511176559) := rfl
  have hBridge7 : q11EdgeS001G031082F00LogH0 = N3.frac (1078398882594925807800828481177017635886920781620113098219507606682980455526678100251699303086499072946059690806634105612940868) (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315) := rfl
  have hBridge8 : q11EdgeS001G031082F00LogP6 = N3.frac (1302924460097796447880844154318911211136943418462536713746975305258663868876396025127403692418782951082136462123468344845690923201) (17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1156999548783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156999548782 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2256511176559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256511176558 rfl
  have hInt15 : (0 : Int) * 2256511176559 ≤ (57487921007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57487921007 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G031082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57487921007 : Int) * (1078398882594925807800828481177017635886920781620113098219507606682980455526678100251699303086499072946059690806634105612940868 : Int) * (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 : Int) = (61994909776654162017879692115060176235713190278243759272849085639426805718642547208386516353353609993701810276998625575028839936546014076 : Int) * 2256511176559 * 1078165530561553921468281877079517315052244600123791907139986489432807600747348810612360468108893977195781826724868469906316315 := rfl
  have hBridge21 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0) = N3.frac (61994909776654162017879692115060176235713190278243759272849085639426805718642547208386516353353609993701810276998625575028839936546014076) (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (61994909776654162017879692115060176235713190278243759272849085639426805718642547208386516353353609993701810276998625575028839936546014076 : Int) * (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 : Int) = (123989819553308324035759384230120352471426380556487518545698171278853611437285094416773032706707219987403620553997251150057679873092028152 : Int) * 1 * 2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) = N3.frac (123989819553308324035759384230120352471426380556487518545698171278853611437285094416773032706707219987403620553997251150057679873092028152) (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39326686499706487769253364468636960983078291886944113182878000322914655837373892234273161060127572658640182936653700404259885601830491422496298742625175001250479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57487921007 : Int) * (1302924460097796447880844154318911211136943418462536713746975305258663868876396025127403692418782951082136462123468344845690923201 : Int) * (39326686499706487769253364468636960983078291886944113182878000322914655837373892234273161060127572658640182936653700404259885601830491422496298742625175001250479 : Int) = (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407 : Int) * 2256511176559 * 17428092937557063451991059847945534185148098853221157688574804193658175036275101696635859786988321584857823531877857204967002310230940833185220978881 := rfl
  have hBridge31 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) = N3.frac (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407) (39326686499706487769253364468636960983078291886944113182878000322914655837373892234273161060127572658640182936653700404259885601830491422496298742625175001250479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2256511176559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57487921007 : Int) * (57487921007 : Int) * (5091842689935682471080481 : Int) = (3304861061707071894049 : Int) * 2256511176559 * 2256511176559 := rfl
  have hBridge36 : (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) = N3.frac (3304861061707071894049) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G031082F00LogY ^ 2) = (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogY) := pow_two q11EdgeS001G031082F00LogY
  have hBridge38 : (q11EdgeS001G031082F00LogY ^ 2) = N3.frac (3304861061707071894049) (5091842689935682471080481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5091842689935682471080481 - (3304861061707071894049 : Int) * 1) * (5091842689935682471080481 : Int) = (5088537828873975399186432 : Int) * 1 * 5091842689935682471080481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2)) = N3.frac (5088537828873975399186432) (5091842689935682471080481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39326686499706487769253364468636960983078291886944113182878000322914655837373892234273161060127572658640182936653700404259885601830491422496298742625175001250479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5091842689935682471080481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39301161509479328403030916880796932767750868085676911660424887264313269459063234997527287616333119847927632433756547537631067288145742616952933287943923132530688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5088537828873975399186432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407 : Int) * 5091842689935682471080481 * (39301161509479328403030916880796932767750868085676911660424887264313269459063234997527287616333119847927632433756547537631067288145742616952933287943923132530688 : Int) = (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407 : Int) * 39326686499706487769253364468636960983078291886944113182878000322914655837373892234273161060127572658640182936653700404259885601830491422496298742625175001250479 * (5088537828873975399186432 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))) = N3.frac (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407) (39301161509479328403030916880796932767750868085676911660424887264313269459063234997527287616333119847927632433756547537631067288145742616952933287943923132530688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39301161509479328403030916880796932767750868085676911660424887264313269459063234997527287616333119847927632433756547537631067288145742616952933287943923132530688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407 : Int) * (19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344 : Int) = (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407 : Int) * 1 * 39301161509479328403030916880796932767750868085676911660424887264313269459063234997527287616333119847927632433756547537631067288145742616952933287943923132530688 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2)))) = N3.frac (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407) (19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G031082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G031082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G031082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G031082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((72312471799 : Int) * 1099511627776 - (1156999548783 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G031082F00LogUp - q11EdgeS001G031082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156999548783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1156999548783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1156999548783 : Int) = (1 : Int) * 1099511627776 * (1156999548783 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G031082F00LogUp - q11EdgeS001G031082F00LogDown) / q11EdgeS001G031082F00LogDown) = N3.frac (1) (1156999548783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((123989819553308324035759384230120352471426380556487518545698171278853611437285094416773032706707219987403620553997251150057679873092028152 : Int) * 19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344 - (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407 : Int) * 2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085) * (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) = (105154481198711253565868507008628448554275865225816477267426112510878579839110147054383675575300007060234726304256036460820236496155203409817878199609108490481209 : Int) * 2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 * 19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) = N3.frac (105154481198711253565868507008628448554275865225816477267426112510878579839110147054383675575300007060234726304256036460820236496155203409817878199609108490481209) (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G031082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((105154481198711253565868507008628448554275865225816477267426112510878579839110147054383675575300007060234726304256036460820236496155203409817878199609108490481209 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120) * (196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 : Int) = (419205574498215406267211685616881098620160385477685261344199818231660112362557834319939620635081846962367630565296558347805354518511524504493042146589896772649333435422134255337 : Int) * 2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) + ((q11EdgeS001G031082F00LogK : Rat) * L2.lo)) = N3.frac (419205574498215406267211685616881098620160385477685261344199818231660112362557834319939620635081846962367630565296558347805354518511524504493042146589896772649333435422134255337) (196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((123989819553308324035759384230120352471426380556487518545698171278853611437285094416773032706707219987403620553997251150057679873092028152 : Int) * 19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344 + (74902418440190245690539161291963285592087301900002855988723487333889780196331260539372970580771119054888206103348395689354115397315991583407 : Int) * 2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085) * (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) = (105154481198711253581598014881068400149289089097128767241764445909879179596742079394500529416529571773503050126217971462346759777858366504582242433045466722996679 : Int) * 2432892569892810511303713027248958631388353143179192153428933385985388699737077992334866785160620346214242565314803220612823912466267260085 * 19650580754739664201515458440398466383875434042838455830212443632156634729531617498763643808166559923963816216878273768815533644072871308476466643971961566265344 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) = N3.frac (105154481198711253581598014881068400149289089097128767241764445909879179596742079394500529416529571773503050126217971462346759777858366504582242433045466722996679) (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156999548783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((105154481198711253581598014881068400149289089097128767241764445909879179596742079394500529416529571773503050126217971462346759777858366504582242433045466722996679 : Int) * 1156999548783 + (1 : Int) * 2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120) * (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) = (105154481200494582694749334837817112388291275195794562795941032280725401788182256751167189900912222060057763298537949143829549969168455342086137402263275991077319 : Int) * 2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 * 1156999548783 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) + ((q11EdgeS001G031082F00LogUp - q11EdgeS001G031082F00LogDown) / q11EdgeS001G031082F00LogDown)) = N3.frac (105154481200494582694749334837817112388291275195794562795941032280725401788182256751167189900912222060057763298537949143829549969168455342086137402263275991077319) (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G031082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((105154481200494582694749334837817112388291275195794562795941032280725401788182256751167189900912222060057763298537949143829549969168455342086137402263275991077319 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120) * (196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 : Int) = (419205574498385477786593281301593666717989515591163311808776127578177764448395105956989567826836633884053191248914567825330866792426806579368411437946662706903617053667370451223 : Int) * 2063310979247664741159123136241838970306920574498037862172306581376446646600819837370182599857488792016200702772218745725631032627651487390028997617055964457861120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) + ((q11EdgeS001G031082F00LogUp - q11EdgeS001G031082F00LogDown) / q11EdgeS001G031082F00LogDown)) + ((q11EdgeS001G031082F00LogK : Rat) * L2.hi)) = N3.frac (419205574498385477786593281301593666717989515591163311808776127578177764448395105956989567826836633884053191248914567825330866792426806579368411437946662706903617053667370451223) (196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342405611907 : Int) * 196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 ≤ (419205574498215406267211685616881098620160385477685261344199818231660112362557834319939620635081846962367630565296558347805354518511524504493042146589896772649333435422134255337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147281708323478047605523320312992482149426191766681515502617111824627881879198212053162538554241209428226883946048198433410509492560122030192536781521898838373012785594485440512 rfl
  have hInt114 : (419205574498215406267211685616881098620160385477685261344199818231660112362557834319939620635081846962367630565296558347805354518511524504493042146589896772649333435422134255337 : Int) * 1099511627776 < ((2342405611907 : Int)+1) * 196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49490960443274647588637440208117954319358195297111462991293351639770182409972991309319780310341690811355244843111456729937786923498560162612657845959176873626987214405514559487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) + ((q11EdgeS001G031082F00LogK : Rat) * L2.lo))) = N3.frac (2342405611907) 1099511627776 := root129_rdn_cert (2342405611907 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342405611909 : Int)-1) * 196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 < (419205574498385477786593281301593666717989515591163311808776127578177764448395105956989567826836633884053191248914567825330866792426806579368411437946662706903617053667370451223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137504652670321156605975587721236908660992667856259452764853130376810031093490716111825993792185370068709692779959832130921191944913441706188662076993600923963635281804339970047 rfl
  have hInt118 : (419205574498385477786593281301593666717989515591163311808776127578177764448395105956989567826836633884053191248914567825330866792426806579368411437946662706903617053667370451223 : Int) * 1099511627776 ≤ (2342405611909 : Int) * 196772668766752695194160760521110436468784387063792978493910463464398064289171203362482318864582900239582128789159655163348296416058682192805194627481075712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59268016096431538588185172799873527807791719207533525729057333087588033195680487250656325072397530170872436009199823032427104471145240486616532550487474788036364718195660029952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) + ((q11EdgeS001G031082F00LogUp - q11EdgeS001G031082F00LogDown) / q11EdgeS001G031082F00LogDown)) + ((q11EdgeS001G031082F00LogK : Rat) * L2.hi))) = N3.frac (2342405611909) 1099511627776 := root129_rup_cert (2342405611909 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G031082F00LogPositive.lo = N3.frac (2342405611907) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G031082F00LogPositive.hi = N3.frac (2342405611909) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342405611907 : Int) * 1099511627776 = (2342405611907 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) + ((q11EdgeS001G031082F00LogK : Rat) * L2.lo))) = q11EdgeS001G031082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342405611909 : Int) * 1099511627776 = (2342405611909 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F00LogY * q11EdgeS001G031082F00LogP6) / ((1 : Rat) - (q11EdgeS001G031082F00LogY ^ 2))))) + ((q11EdgeS001G031082F00LogUp - q11EdgeS001G031082F00LogDown) / q11EdgeS001G031082F00LogDown)) + ((q11EdgeS001G031082F00LogK : Rat) * L2.hi))) = q11EdgeS001G031082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G031082F00LogValue : QI := ⟨((2342405611907 : Rat) / 1099511627776), ((2342405611909 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082F00LogValue_exact : logI q11EdgeS001G031082F00LogArgument = q11EdgeS001G031082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082F00LogArgument q11EdgeS001G031082F00LogK q11EdgeS001G031082F00LogPositive q11EdgeS001G031082F00LogValue q11EdgeS001G031082F00LogK_exact q11EdgeS001G031082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F00LogArgument = N3.frac (338763686763935138639241421816271675962281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (338763686763935138639241421816271675962281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338763686763935138639241421816271675962280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F00LogPositive.lo = N3.frac (2342405611907) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G031082F00LogPositive.hi = N3.frac (2342405611909) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G031082F00LogValue.lo = N3.frac (2342405611907) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G031082F00LogValue.hi = N3.frac (2342405611909) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2342405611907 : Int) * 1099511627776 = (2342405611907 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G031082F00LogPositive.lo = q11EdgeS001G031082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2342405611909 : Int) * 1099511627776 = (2342405611909 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G031082F00LogPositive.hi = q11EdgeS001G031082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082F00AtanMagnitude : Rat := ((193830273539859584303 : Rat) / 8380614530000000000)
def q11EdgeS001G031082F00AtanReduced : Rat := ((8380614530000000000 : Rat) / 193830273539859584303)
def q11EdgeS001G031082F00AtanRatio : Rat := ((8380614530000000000 : Rat) / 193830273539859584303)
def q11EdgeS001G031082F00AtanDown : Rat := ((11884860599 : Rat) / 274877906944)
def q11EdgeS001G031082F00AtanUp : Rat := ((47539442397 : Rat) / 1099511627776)
def q11EdgeS001G031082F00AtanIndex : Nat := 0
theorem q11EdgeS001G031082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082F00AtanArgument = q11EdgeS001G031082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082F00AtanArgument = N3.frac (193830273539859584303) (8380614530000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt5 : (0 : Int) * 8380614530000000000 ≤ (193830273539859584303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193830273539859584303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082F00AtanMagnitude = N3.frac (193830273539859584303) (8380614530000000000) := rfl
  have hInt8 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (193830273539859584303 : Int) * 8380614530000000000 = (193830273539859584303 : Int) * 8380614530000000000 := rfl
  have hBridge11 : q11EdgeS001G031082F00AtanArgument = q11EdgeS001G031082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082F00AtanMagnitude = q11EdgeS001G031082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G031082F00AtanMagnitude = N3.frac (193830273539859584303) (8380614530000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt5 : (1 : Int) * 8380614530000000000 < (193830273539859584303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185449659009859584302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8380614530000000000 * (193830273539859584303 : Int) = (8380614530000000000 : Int) * 1 * (193830273539859584303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082F00AtanMagnitude) = N3.frac (8380614530000000000) (193830273539859584303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082F00AtanReduced = N3.frac (8380614530000000000) (193830273539859584303) := rfl
  have hInt14 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8380614530000000000 : Int) * 193830273539859584303 = (8380614530000000000 : Int) * 193830273539859584303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082F00AtanMagnitude) = q11EdgeS001G031082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082F00AtanIndex_exact : atIdx q11EdgeS001G031082F00AtanReduced = q11EdgeS001G031082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G031082F00AtanReduced = N3.frac (8380614530000000000) (193830273539859584303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (193830273539859584303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193830273539859584302 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8380614530000000000 : Int) * 8 < (1 : Int) * 193830273539859584303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126785357299859584302 rfl
  have hBridge13 : q11EdgeS001G031082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082F00AtanIndex]
theorem q11EdgeS001G031082F00AtanRatio_exact : (q11EdgeS001G031082F00AtanReduced - (q11EdgeS001G031082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082F00AtanReduced * ((q11EdgeS001G031082F00AtanIndex : Rat) / 4)) = q11EdgeS001G031082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G031082F00AtanReduced = N3.frac (8380614530000000000) (193830273539859584303) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8380614530000000000 : Int) * 1 - (0 : Int) * 193830273539859584303) * (193830273539859584303 : Int) = (8380614530000000000 : Int) * 193830273539859584303 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082F00AtanReduced - ((q11EdgeS001G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8380614530000000000) (193830273539859584303) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8380614530000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 193830273539859584303 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082F00AtanReduced * ((q11EdgeS001G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082F00AtanReduced * ((q11EdgeS001G031082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8380614530000000000 : Int) * 1 * (193830273539859584303 : Int) = (8380614530000000000 : Int) * 193830273539859584303 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F00AtanReduced - ((q11EdgeS001G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F00AtanReduced * ((q11EdgeS001G031082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8380614530000000000) (193830273539859584303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082F00AtanRatio = N3.frac (8380614530000000000) (193830273539859584303) := rfl
  have hInt35 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (193830273539859584303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8380614530000000000 : Int) * 193830273539859584303 = (8380614530000000000 : Int) * 193830273539859584303 := rfl
  have hBridge38 : ((q11EdgeS001G031082F00AtanReduced - ((q11EdgeS001G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F00AtanReduced * ((q11EdgeS001G031082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082F00AtanDown_exact : rdn q11EdgeS001G031082F00AtanRatio = q11EdgeS001G031082F00AtanDown := by
  have hBridge1 : q11EdgeS001G031082F00AtanRatio = N3.frac (8380614530000000000) (193830273539859584303) := rfl
  have hInt2 : 0 < (193830273539859584303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47539442396 : Int) * 193830273539859584303 ≤ (8380614530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94419467379025690012 rfl
  have hInt4 : (8380614530000000000 : Int) * 1099511627776 < ((47539442396 : Int)+1) * 193830273539859584303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99410806160833894290 rfl
  have hBridge5 : (rdn q11EdgeS001G031082F00AtanRatio) = N3.frac (47539442396) 1099511627776 := root129_rdn_cert (47539442396 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47539442396 : Int) * 274877906944 = (11884860599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082F00AtanRatio) = q11EdgeS001G031082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082F00AtanUp_exact : rup q11EdgeS001G031082F00AtanRatio = q11EdgeS001G031082F00AtanUp := by
  have hBridge1 : q11EdgeS001G031082F00AtanRatio = N3.frac (8380614530000000000) (193830273539859584303) := rfl
  have hInt2 : 0 < (193830273539859584303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47539442397 : Int)-1) * 193830273539859584303 < (8380614530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94419467379025690011 rfl
  have hInt4 : (8380614530000000000 : Int) * 1099511627776 ≤ (47539442397 : Int) * 193830273539859584303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99410806160833894291 rfl
  have hBridge5 : (rup q11EdgeS001G031082F00AtanRatio) = N3.frac (47539442397) 1099511627776 := root129_rup_cert (47539442397 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F00AtanUp = N3.frac (47539442397) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47539442397 : Int) * 1099511627776 = (47539442397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082F00AtanRatio) = q11EdgeS001G031082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082F00AtanH0 : Rat := ((8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G031082F00AtanH1 : Rat := ((37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G031082F00AtanH2 : Rat := ((298533302895193808321351362230438185063548874889408325306948239830252533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G031082F00AtanH3 : Rat := ((564369557558208184727690192366246574810321684895 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G031082F00AtanH4 : Rat := ((829865251781938593861287 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G031082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F00AtanP1 : Rat := ((141249911457662638801 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G031082F00AtanP2 : Rat := ((19951537486797535206787884376294590717601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G031082F00AtanP3 : Rat := ((2818152903454388817322986925591145819373629821870553856236401 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G031082F00AtanP4 : Rat := ((398063848087087307345902535974616706455813320621876318945123695894848672131195201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G031082F00AtanP5 : Rat := ((56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G031082F00AtanP6 : Rat := ((7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G031082F00AtanH6_exact : hsum (-q11EdgeS001G031082F00AtanDown ^ 2) 6 0 = q11EdgeS001G031082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge8 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (-141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082F00AtanH5_exact : hsum (-q11EdgeS001G031082F00AtanDown ^ 2) 5 1 = q11EdgeS001G031082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge8 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (-141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-141249911457662638801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH6)) = q11EdgeS001G031082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F00AtanDown ^ 2) 5 0 q11EdgeS001G031082F00AtanH6 q11EdgeS001G031082F00AtanH5 q11EdgeS001G031082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_48db6ab73c7be892 : q11EdgeS001G031082F00AtanH4 = N3.frac (829865251781938593861287) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanH4_exact : hsum (-q11EdgeS001G031082F00AtanDown ^ 2) 4 2 = q11EdgeS001G031082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge8 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (-141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F00AtanH4 = N3.frac (829865251781938593861287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_48db6ab73c7be892
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-141249911457662638801 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-141249911457662638801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH5) = N3.frac (-141249911457662638801) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-141249911457662638801 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829865251781938593861287 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH5)) = N3.frac (829865251781938593861287) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829865251781938593861287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829865251781938593861287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH5)) = q11EdgeS001G031082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F00AtanDown ^ 2) 4 1 q11EdgeS001G031082F00AtanH5 q11EdgeS001G031082F00AtanH4 q11EdgeS001G031082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_50db3f5912117bab : q11EdgeS001G031082F00AtanH3 = N3.frac (564369557558208184727690192366246574810321684895) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanH3_exact : hsum (-q11EdgeS001G031082F00AtanDown ^ 2) 3 3 = q11EdgeS001G031082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge8 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (-141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F00AtanH3 = N3.frac (564369557558208184727690192366246574810321684895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_50db3f5912117bab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F00AtanH4 = N3.frac (829865251781938593861287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_48db6ab73c7be892
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-141249911457662638801 : Int) * (829865251781938593861287 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-117218393335989738770150219393357028177996887 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH4) = N3.frac (-117218393335989738770150219393357028177996887) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-117218393335989738770150219393357028177996887 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564369557558208184727690192366246574810321684895 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH4)) = N3.frac (564369557558208184727690192366246574810321684895) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564369557558208184727690192366246574810321684895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564369557558208184727690192366246574810321684895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH4)) = q11EdgeS001G031082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F00AtanDown ^ 2) 3 2 q11EdgeS001G031082F00AtanH4 q11EdgeS001G031082F00AtanH3 q11EdgeS001G031082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50244782f7f29fac : q11EdgeS001G031082F00AtanH2 = N3.frac (298533302895193808321351362230438185063548874889408325306948239830252533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanH2_exact : hsum (-q11EdgeS001G031082F00AtanDown ^ 2) 2 4 = q11EdgeS001G031082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge8 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (-141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F00AtanH2 = N3.frac (298533302895193808321351362230438185063548874889408325306948239830252533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_50244782f7f29fac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F00AtanH3 = N3.frac (564369557558208184727690192366246574810321684895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_50db3f5912117bab
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-141249911457662638801 : Int) * (564369557558208184727690192366246574810321684895 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-79717150034497144383300210887095969147956493544308472705718122610895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH3) = N3.frac (-79717150034497144383300210887095969147956493544308472705718122610895) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-79717150034497144383300210887095969147956493544308472705718122610895 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298533302895193808321351362230438185063548874889408325306948239830252533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH3)) = N3.frac (298533302895193808321351362230438185063548874889408325306948239830252533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298533302895193808321351362230438185063548874889408325306948239830252533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298533302895193808321351362230438185063548874889408325306948239830252533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH3)) = q11EdgeS001G031082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F00AtanDown ^ 2) 2 3 q11EdgeS001G031082F00AtanH3 q11EdgeS001G031082F00AtanH2 q11EdgeS001G031082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ecef6f45fb5c55e7 : q11EdgeS001G031082F00AtanH1 = N3.frac (37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanH1_exact : hsum (-q11EdgeS001G031082F00AtanDown ^ 2) 1 5 = q11EdgeS001G031082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge8 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (-141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F00AtanH1 = N3.frac (37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ecef6f45fb5c55e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F00AtanH2 = N3.frac (298533302895193808321351362230438185063548874889408325306948239830252533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_50244782f7f29fac
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-141249911457662638801 : Int) * (298533302895193808321351362230438185063548874889408325306948239830252533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-42167802601109706926134550771444411759906152740976022751986707763185985134810149562994332933 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH2) = N3.frac (-42167802601109706926134550771444411759906152740976022751986707763185985134810149562994332933) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-42167802601109706926134550771444411759906152740976022751986707763185985134810149562994332933 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH2)) = N3.frac (37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH2)) = q11EdgeS001G031082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F00AtanDown ^ 2) 1 4 q11EdgeS001G031082F00AtanH2 q11EdgeS001G031082F00AtanH1 q11EdgeS001G031082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f4306f88d87772b0 : q11EdgeS001G031082F00AtanH0 = N3.frac (8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanH0_exact : hsum (-q11EdgeS001G031082F00AtanDown ^ 2) 0 6 = q11EdgeS001G031082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge8 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (-141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F00AtanH0 = N3.frac (8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f4306f88d87772b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F00AtanH1 = N3.frac (37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ecef6f45fb5c55e7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-141249911457662638801 : Int) * (37602257040060193167314741771033864004471229762205525889003888796305780434491652180706189175547 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5311315477516773901353442956977570490856923152189753571186543887197529791025550254906870992223437764070542642599147 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH1) = N3.frac (-5311315477516773901353442956977570490856923152189753571186543887197529791025550254906870992223437764070542642599147) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5311315477516773901353442956977570490856923152189753571186543887197529791025550254906870992223437764070542642599147 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH1)) = N3.frac (8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F00AtanDown ^ 2)) * q11EdgeS001G031082F00AtanH1)) = q11EdgeS001G031082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F00AtanDown ^ 2) 0 5 q11EdgeS001G031082F00AtanH1 q11EdgeS001G031082F00AtanH0 q11EdgeS001G031082F00AtanH1_exact hBridge33
theorem q11EdgeS001G031082F00AtanP0_exact : (q11EdgeS001G031082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69d49a7a5c0df275 : q11EdgeS001G031082F00AtanP1 = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanP1_exact : (q11EdgeS001G031082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G031082F00AtanP1 = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69d49a7a5c0df275
  have hBridge2 : q11EdgeS001G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge10 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (141249911457662638801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F00AtanP0 * (q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141249911457662638801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (141249911457662638801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F00AtanP0 * (q11EdgeS001G031082F00AtanDown ^ 2)) = q11EdgeS001G031082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00AtanDown ^ 2) 0 q11EdgeS001G031082F00AtanP0 q11EdgeS001G031082F00AtanP1 q11EdgeS001G031082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_35e7877590f49877 : q11EdgeS001G031082F00AtanP2 = N3.frac (19951537486797535206787884376294590717601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanP2_exact : (q11EdgeS001G031082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G031082F00AtanP2 = N3.frac (19951537486797535206787884376294590717601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_35e7877590f49877
  have hBridge2 : q11EdgeS001G031082F00AtanP1 = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69d49a7a5c0df275
  have hBridge3 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge10 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141249911457662638801 : Int) * (141249911457662638801 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (19951537486797535206787884376294590717601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F00AtanP1 * (q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (19951537486797535206787884376294590717601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19951537486797535206787884376294590717601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (19951537486797535206787884376294590717601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F00AtanP1 * (q11EdgeS001G031082F00AtanDown ^ 2)) = q11EdgeS001G031082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00AtanDown ^ 2) 1 q11EdgeS001G031082F00AtanP1 q11EdgeS001G031082F00AtanP2 q11EdgeS001G031082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0c828a22a63f389 : q11EdgeS001G031082F00AtanP3 = N3.frac (2818152903454388817322986925591145819373629821870553856236401) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanP3_exact : (q11EdgeS001G031082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G031082F00AtanP3 = N3.frac (2818152903454388817322986925591145819373629821870553856236401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e0c828a22a63f389
  have hBridge2 : q11EdgeS001G031082F00AtanP2 = N3.frac (19951537486797535206787884376294590717601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_35e7877590f49877
  have hBridge3 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge10 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19951537486797535206787884376294590717601 : Int) * (141249911457662638801 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2818152903454388817322986925591145819373629821870553856236401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F00AtanP2 * (q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (2818152903454388817322986925591145819373629821870553856236401) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2818152903454388817322986925591145819373629821870553856236401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2818152903454388817322986925591145819373629821870553856236401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F00AtanP2 * (q11EdgeS001G031082F00AtanDown ^ 2)) = q11EdgeS001G031082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00AtanDown ^ 2) 2 q11EdgeS001G031082F00AtanP2 q11EdgeS001G031082F00AtanP3 q11EdgeS001G031082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a9f4d23dc39a5750 : q11EdgeS001G031082F00AtanP4 = N3.frac (398063848087087307345902535974616706455813320621876318945123695894848672131195201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanP4_exact : (q11EdgeS001G031082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G031082F00AtanP4 = N3.frac (398063848087087307345902535974616706455813320621876318945123695894848672131195201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a9f4d23dc39a5750
  have hBridge2 : q11EdgeS001G031082F00AtanP3 = N3.frac (2818152903454388817322986925591145819373629821870553856236401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e0c828a22a63f389
  have hBridge3 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge10 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2818152903454388817322986925591145819373629821870553856236401 : Int) * (141249911457662638801 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (398063848087087307345902535974616706455813320621876318945123695894848672131195201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F00AtanP3 * (q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (398063848087087307345902535974616706455813320621876318945123695894848672131195201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (398063848087087307345902535974616706455813320621876318945123695894848672131195201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (398063848087087307345902535974616706455813320621876318945123695894848672131195201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F00AtanP3 * (q11EdgeS001G031082F00AtanDown ^ 2)) = q11EdgeS001G031082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00AtanDown ^ 2) 3 q11EdgeS001G031082F00AtanP3 q11EdgeS001G031082F00AtanP4 q11EdgeS001G031082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ad1ccc6244f7a3e : q11EdgeS001G031082F00AtanP5 = N3.frac (56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanP5_exact : (q11EdgeS001G031082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G031082F00AtanP5 = N3.frac (56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5ad1ccc6244f7a3e
  have hBridge2 : q11EdgeS001G031082F00AtanP4 = N3.frac (398063848087087307345902535974616706455813320621876318945123695894848672131195201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a9f4d23dc39a5750
  have hBridge3 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge10 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (398063848087087307345902535974616706455813320621876318945123695894848672131195201 : Int) * (141249911457662638801 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F00AtanP4 * (q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F00AtanP4 * (q11EdgeS001G031082F00AtanDown ^ 2)) = q11EdgeS001G031082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00AtanDown ^ 2) 4 q11EdgeS001G031082F00AtanP4 q11EdgeS001G031082F00AtanP5 q11EdgeS001G031082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef0a87eae9717082 : q11EdgeS001G031082F00AtanP6 = N3.frac (7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanP6_exact : (q11EdgeS001G031082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G031082F00AtanP6 = N3.frac (7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ef0a87eae9717082
  have hBridge2 : q11EdgeS001G031082F00AtanP5 = N3.frac (56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5ad1ccc6244f7a3e
  have hBridge3 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11884860599 : Int) * (11884860599 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141249911457662638801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F00AtanDown ^ 2) = (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanDown) := pow_two q11EdgeS001G031082F00AtanDown
  have hBridge10 : (q11EdgeS001G031082F00AtanDown ^ 2) = N3.frac (141249911457662638801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56226483296797553538655152555088374335097671201561631326460522385416059671589796775010775159687594001 : Int) * (141249911457662638801 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F00AtanP5 * (q11EdgeS001G031082F00AtanDown ^ 2)) = N3.frac (7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F00AtanP5 * (q11EdgeS001G031082F00AtanDown ^ 2)) = q11EdgeS001G031082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F00AtanDown ^ 2) 5 q11EdgeS001G031082F00AtanP5 q11EdgeS001G031082F00AtanP6 q11EdgeS001G031082F00AtanP5_exact hBridge19
def q11EdgeS001G031082F00AtanSeries : QI := ⟨((99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Rat) / (45045 * 2 ^ 494)), ((99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G031082F00AtanShifted : QI := ⟨((99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Rat) / (45045 * 2 ^ 494)), ((99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G031082F00AtanPositive : QI := ⟨((67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813 : Rat) / (859165191650390625 * 2 ^ 494)), ((67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G031082F00AtanValue : QI := ⟨((1679598974437 : Rat) / 1099511627776), ((1679598974439 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_beae0409fffba1a5 : q11EdgeS001G031082F00AtanSeries.lo = N3.frac (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07aefb79ae8bf443 : q11EdgeS001G031082F00AtanSeries.hi = N3.frac (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanSeries_exact : atser q11EdgeS001G031082F00AtanRatio = q11EdgeS001G031082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082F00AtanRatio q11EdgeS001G031082F00AtanDown q11EdgeS001G031082F00AtanUp q11EdgeS001G031082F00AtanH0 q11EdgeS001G031082F00AtanP6 q11EdgeS001G031082F00AtanSeries
    q11EdgeS001G031082F00AtanDown_exact q11EdgeS001G031082F00AtanUp_exact q11EdgeS001G031082F00AtanH0_exact q11EdgeS001G031082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F00AtanDown = N3.frac (11884860599) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G031082F00AtanUp = N3.frac (47539442397) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082F00AtanH0 = N3.frac (8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f4306f88d87772b0
  have hBridge7 : q11EdgeS001G031082F00AtanP6 = N3.frac (7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ef0a87eae9717082
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11884860599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11884860599 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11884860599 : Int) * (8527685651429162630507826178730373794171724112607983540456365746469766591348839122779495164831291105698114831508220693 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (101350355199328102986885658712733351350893659745832862712810383738951752306248352354711745449614422144410669349569575858832175107 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanH0) = N3.frac (101350355199328102986885658712733351350893659745832862712810383738951752306248352354711745449614422144410669349569575858832175107) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11884860599 : Int) * (7941985787248401738465493783279647947084193151485927518053921276855754696845193050561822858225634495236510340280397432801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (94389393960686526447211649785979732884892164121800738262288910140750729602944624489170823301343406464211654929454578061157355107799 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanP6) = N3.frac (94389393960686526447211649785979732884892164121800738262288910140750729602944624489170823301343406464211654929454578061157355107799) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (94389393960686526447211649785979732884892164121800738262288910140750729602944624489170823301343406464211654929454578061157355107799 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (94389393960686526447211649785979732884892164121800738262288910140750729602944624489170823301343406464211654929454578061157355107799 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanP6) / (13 : Rat)) = N3.frac (94389393960686526447211649785979732884892164121800738262288910140750729602944624489170823301343406464211654929454578061157355107799) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((101350355199328102986885658712733351350893659745832862712810383738951752306248352354711745449614422144410669349569575858832175107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (94389393960686526447211649785979732884892164121800738262288910140750729602944624489170823301343406464211654929454578061157355107799 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanH0) - ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanP6) / (13 : Rat))) = N3.frac (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((101350355199328102986885658712733351350893659745832862712810383738951752306248352354711745449614422144410669349569575858832175107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (94389393960686526447211649785979732884892164121800738262288910140750729602944624489170823301343406464211654929454578061157355107799 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99551612247409985591510057592162371812174777209924141194489842357030680023544104353432924460330688320472419190998612272981790101019869652487156834941711 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanH0) + ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanP6) / (13 : Rat))) = N3.frac (99551612247409985591510057592162371812174777209924141194489842357030680023544104353432924460330688320472419190998612272981790101019869652487156834941711) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47539442397 : Int) * 274877906944 - (11884860599 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G031082F00AtanUp - q11EdgeS001G031082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((99551612247409985591510057592162371812174777209924141194489842357030680023544104353432924460330688320472419190998612272981790101019869652487156834941711 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanH0) + ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F00AtanUp - q11EdgeS001G031082F00AtanDown)) = N3.frac (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082F00AtanSeries.lo = N3.frac (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_beae0409fffba1a5
  have hBridge52 : q11EdgeS001G031082F00AtanSeries.hi = N3.frac (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07aefb79ae8bf443
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanH0) - ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanP6) / (13 : Rat))) = q11EdgeS001G031082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanH0) + ((q11EdgeS001G031082F00AtanDown * q11EdgeS001G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F00AtanUp - q11EdgeS001G031082F00AtanDown)) = q11EdgeS001G031082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_577fceaa98fc8412 : q11EdgeS001G031082F00AtanShifted.lo = N3.frac (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55d4445051ee1c26 : q11EdgeS001G031082F00AtanShifted.hi = N3.frac (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanShifted_exact : atanS q11EdgeS001G031082F00AtanReduced = q11EdgeS001G031082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082F00AtanReduced q11EdgeS001G031082F00AtanRatio q11EdgeS001G031082F00AtanIndex q11EdgeS001G031082F00AtanSeries q11EdgeS001G031082F00AtanShifted
    q11EdgeS001G031082F00AtanIndex_exact q11EdgeS001G031082F00AtanRatio_exact q11EdgeS001G031082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F00AtanSeries.lo = N3.frac (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_beae0409fffba1a5
  have hBridge5 : q11EdgeS001G031082F00AtanSeries.hi = N3.frac (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07aefb79ae8bf443
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082F00AtanSeries.lo) = N3.frac (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082F00AtanSeries.hi) = N3.frac (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082F00AtanShifted.lo = N3.frac (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_577fceaa98fc8412
  have hBridge17 : q11EdgeS001G031082F00AtanShifted.hi = N3.frac (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55d4445051ee1c26
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082F00AtanSeries.lo) = q11EdgeS001G031082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082F00AtanSeries.hi) = q11EdgeS001G031082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_561237ece48fde51 : q11EdgeS001G031082F00AtanPositive.lo = N3.frac (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28298dac677bd4db : q11EdgeS001G031082F00AtanPositive.hi = N3.frac (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F00AtanPositive_exact : atanP q11EdgeS001G031082F00AtanMagnitude = q11EdgeS001G031082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082F00AtanMagnitude q11EdgeS001G031082F00AtanReduced q11EdgeS001G031082F00AtanShifted q11EdgeS001G031082F00AtanPositive
    q11EdgeS001G031082F00AtanReduced_exact q11EdgeS001G031082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F00AtanMagnitude = N3.frac (193830273539859584303) (8380614530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt7 : (1 : Int) * 8380614530000000000 < (193830273539859584303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185449659009859584302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082F00AtanShifted.lo = N3.frac (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_577fceaa98fc8412
  have hBridge24 : q11EdgeS001G031082F00AtanShifted.hi = N3.frac (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55d4445051ee1c26
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (99551612249505374413007376784789206431458947721921566800388097846654982488957985744349277065529297976754113898882423331270062740060897884830257454430991 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F00AtanShifted.hi) = N3.frac (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (99551612247409984937391557444604743532998044193084592302187144992951563865881957078030368311924440610518613712688805475995021439899643688666685937894641 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F00AtanShifted.lo) = N3.frac (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082F00AtanPositive.lo = N3.frac (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_561237ece48fde51
  have hBridge46 : q11EdgeS001G031082F00AtanPositive.hi = N3.frac (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28298dac677bd4db
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F00AtanShifted.hi) = q11EdgeS001G031082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F00AtanShifted.lo) = q11EdgeS001G031082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082F00AtanValue_exact : atanI q11EdgeS001G031082F00AtanArgument = q11EdgeS001G031082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082F00AtanArgument q11EdgeS001G031082F00AtanMagnitude q11EdgeS001G031082F00AtanPositive q11EdgeS001G031082F00AtanValue
    q11EdgeS001G031082F00AtanMagnitude_exact q11EdgeS001G031082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F00AtanArgument = N3.frac (193830273539859584303) (8380614530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt7 : (0 : Int) * 8380614530000000000 ≤ (193830273539859584303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193830273539859584303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F00AtanPositive.lo = N3.frac (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_561237ece48fde51
  have hBridge10 : q11EdgeS001G031082F00AtanPositive.hi = N3.frac (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28298dac677bd4db
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679598974437 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27176913378228415472686437648861545712135948556182232347088800726106224857972083231211536883327447486321539054719382922723076669663225088672719645851384978296052645888 rfl
  have hInt13 : (67127474129389710824876193453200899171138094510172690541640813650053814847038300466074855847598611844883711627259867146879735034475750770998567713112403755615606664813 : Int) * 1099511627776 < ((1679598974437 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16766575199579043921871077106148821863628302486425150618677050913370297009258023755763209495577238713957962230394292492378627725484756414959105659748615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G031082F00AtanPositive.lo) = N3.frac (1679598974437) 1099511627776 := root129_rdn_cert (1679598974437 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679598974439 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27176927337669506968899904798306768127119820467009309527255010688664229780001041842501298285594049255176484453982335655583223538726444376018942389546226466087675887615 rfl
  have hInt17 : (67127474129429677207611166239339914779620222437509848979293060061930811620247943869671692740717814011102068867954775439927851926051489554342454903234970407213355635091 : Int) * 1099511627776 ≤ (1679598974439 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16766561240137952425657609956703599448644430575598073438510840950812292087229065144473448093310636945103016831131339759518480856421537127612882916053773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G031082F00AtanPositive.hi) = N3.frac (1679598974439) 1099511627776 := root129_rup_cert (1679598974439 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082F00AtanValue.lo = N3.frac (1679598974437) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082F00AtanValue.hi = N3.frac (1679598974439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679598974437 : Int) * 1099511627776 = (1679598974437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082F00AtanPositive.lo) = q11EdgeS001G031082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679598974439 : Int) * 1099511627776 = (1679598974439 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082F00AtanPositive.hi) = q11EdgeS001G031082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082F00 : EV := ⟨⟨((209159650721 : Rat) / 549755813888), ((209159650723 : Rat) / 549755813888)⟩, ⟨((2342405611907 : Rat) / 2199023255552), ((2342405611909 : Rat) / 2199023255552)⟩, ⟨((1679598974437 : Rat) / 1099511627776), ((1679598974439 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082F00AtU_exact : edge q11EdgeS001G031082F00U q11EdgeS001G031082Y = q11EdgeS001G031082F00 := by
  refine q11Edge082_exact q11EdgeS001G031082F00U q11EdgeS001G031082Y q11EdgeS001G031082F00LogArgument q11EdgeS001G031082F00AtanArgument q11EdgeS001G031082F00LogValue q11EdgeS001G031082F00AtanValue q11EdgeS001G031082F00
    q11EdgeS001G031082F00LogArgument_exact q11EdgeS001G031082F00AtanArgument_exact q11EdgeS001G031082F00LogValue_exact q11EdgeS001G031082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F00U = N3.frac (581490820619578752909) (200602689021094205000) := rfl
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
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (581490820619578752909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581490820619578752909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082F00LogValue.lo = N3.frac (2342405611907) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G031082F00LogValue.hi = N3.frac (2342405611909) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2342405611907 : Int) * (2199023255552 : Int) = (2342405611907 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.lo) = N3.frac (2342405611907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2342405611909 : Int) * (2199023255552 : Int) = (2342405611909 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.hi) = N3.frac (2342405611909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082F00AtanValue.lo = N3.frac (1679598974437) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082F00AtanValue.hi = N3.frac (1679598974439) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2342405611907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143382356355 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.lo) - (1 : Rat)) = N3.frac (143382356355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88225995656730405336076255232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581490820619578752909 : Int) * (143382356355 : Int) * (88225995656730405336076255232000 : Int) = (16675104811847564527916946177339 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.lo) - (1 : Rat))) = N3.frac (16675104811847564527916946177339) (88225995656730405336076255232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1679598974437 : Int) * (344632795534103145844047872 : Int) = (65981585483155409857546875 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082F00AtanValue.lo) = N3.frac (65981585483155409857546875) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88225995656730405336076255232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88225995656730405336076255232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((16675104811847564527916946177339 : Int) * 344632795534103145844047872 + (65981585483155409857546875 : Int) * 88225995656730405336076255232000) * (88225995656730405336076255232000 : Int) = (33566390695535349451448946177339 : Int) * 88225995656730405336076255232000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F00AtanValue.lo)) = N3.frac (33566390695535349451448946177339) (88225995656730405336076255232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2342405611909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143382356357 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.hi) - (1 : Rat)) = N3.frac (143382356357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581490820619578752909 : Int) * (143382356357 : Int) * (441129978283652026680381276160000 : Int) = (83375524060400804280823888392513 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.hi) - (1 : Rat))) = N3.frac (83375524060400804280823888392513) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1679598974439 : Int) * (344632795534103145844047872 : Int) = (65981585483233978118765625 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082F00AtanValue.hi) = N3.frac (65981585483233978118765625) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((83375524060400804280823888392513 : Int) * 344632795534103145844047872 + (65981585483233978118765625 : Int) * 441129978283652026680381276160000) * (441129978283652026680381276160000 : Int) = (167831953478940296272843888392513 : Int) * 441129978283652026680381276160000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F00AtanValue.hi)) = N3.frac (167831953478940296272843888392513) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88225995656730405336076255232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (418319301442 : Int) * 88225995656730405336076255232000 ≤ (33566390695535349451448946177339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64863705202691163312279009624064 rfl
  have hInt80 : (33566390695535349451448946177339 : Int) * 1099511627776 < ((418319301442 : Int)+1) * 88225995656730405336076255232000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23362290454039242023797245607935 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F00AtanValue.lo))) = N3.frac (418319301442) 1099511627776 := root129_rdn_cert (418319301442 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441129978283652026680381276160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((418319301446 : Int)-1) * 441129978283652026680381276160000 < (167831953478940296272843888392513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390215426078691821676408590041087 rfl
  have hInt84 : (167831953478940296272843888392513 : Int) * 1099511627776 ≤ (418319301446 : Int) * 441129978283652026680381276160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50914552204960205003972686118912 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F00AtanValue.hi))) = N3.frac (418319301446) 1099511627776 := root129_rup_cert (418319301446 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082F00.g.lo = N3.frac (209159650721) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (418319301442 : Int) * 549755813888 = (209159650721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F00AtanValue.lo))) = q11EdgeS001G031082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082F00.g.hi = N3.frac (209159650723) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (418319301446 : Int) * 549755813888 = (209159650723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F00AtanValue.hi))) = q11EdgeS001G031082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082F00.l.lo = N3.frac (2342405611907) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2342405611907 : Int) * 2199023255552 = (2342405611907 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.lo) = q11EdgeS001G031082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082F00.l.hi = N3.frac (2342405611909) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2342405611909 : Int) * 2199023255552 = (2342405611909 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F00LogValue.hi) = q11EdgeS001G031082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082F00.a.lo = N3.frac (1679598974437) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1679598974437 : Int) * 1099511627776 = (1679598974437 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082F00AtanValue.lo = q11EdgeS001G031082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082F00.a.hi = N3.frac (1679598974439) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1679598974439 : Int) * 1099511627776 = (1679598974439 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082F00AtanValue.hi = q11EdgeS001G031082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082F00_exact : edge (q11EdgeS001G031082X + frequencyEdge 0) q11EdgeS001G031082Y = q11EdgeS001G031082F00 := by
  rw [q11EdgeS001G031082F00U_exact]
  exact q11EdgeS001G031082F00AtU_exact

end Li2Lean.P0.Q11Data
end
