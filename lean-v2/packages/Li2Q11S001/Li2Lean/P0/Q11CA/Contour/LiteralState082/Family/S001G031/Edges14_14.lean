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
def q11EdgeS001G031082E0U : Rat := ((481189476109031650409 : Rat) / 200602689021094205000)
def q11EdgeS001G031082E0LogArgument : Rat := ((232175424217188365555431692158910389867281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082E0AtanArgument : Rat := ((481189476109031650409 : Rat) / 25141843590000000000)
theorem q11EdgeS001G031082E0U_exact : q11EdgeS001G031082X = q11EdgeS001G031082E0U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082E0U = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481189476109031650409 : Int) * 200602689021094205000 = (481189476109031650409 : Int) * 200602689021094205000 := rfl
  have hBridge6 : q11EdgeS001G031082X = q11EdgeS001G031082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G031082E0LogArgument_exact : q11EdgeS001G031082E0U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082E0LogArgument := by
  have hBridge1 : q11EdgeS001G031082E0U = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481189476109031650409 : Int) * (481189476109031650409 : Int) * (40241438842493829491079455484582025000000 : Int) = (231543311918084341467331692158910389867281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082E0U * q11EdgeS001G031082E0U) = N3.frac (231543311918084341467331692158910389867281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0U ^ 2) = (q11EdgeS001G031082E0U * q11EdgeS001G031082E0U) := pow_two q11EdgeS001G031082E0U
  have hBridge8 : (q11EdgeS001G031082E0U ^ 2) = N3.frac (231543311918084341467331692158910389867281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((231543311918084341467331692158910389867281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (232175424217188365555431692158910389867281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082E0U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (232175424217188365555431692158910389867281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082E0LogArgument = N3.frac (232175424217188365555431692158910389867281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232175424217188365555431692158910389867281 : Int) * 40241438842493829491079455484582025000000 = (232175424217188365555431692158910389867281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082E0U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082E0AtanArgument_exact : q11EdgeS001G031082E0U / q11EdgeS001G031082Y = q11EdgeS001G031082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G031082E0U = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481189476109031650409 : Int) * 40120537804218841 * (25141843590000000000 : Int) = (481189476109031650409 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082E0U / q11EdgeS001G031082Y) = N3.frac (481189476109031650409) (25141843590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082E0AtanArgument = N3.frac (481189476109031650409) (25141843590000000000) := rfl
  have hInt10 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481189476109031650409 : Int) * 25141843590000000000 = (481189476109031650409 : Int) * 25141843590000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082E0U / q11EdgeS001G031082Y) = q11EdgeS001G031082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082E0LogK : Int := 3
def q11EdgeS001G031082E0LogDown : Rat := ((792962385147 : Rat) / 1099511627776)
def q11EdgeS001G031082E0LogUp : Rat := ((198240596287 : Rat) / 274877906944)
def q11EdgeS001G031082E0LogY : Rat := ((-306549242629 : Rat) / 1892474012923)
theorem q11EdgeS001G031082E0LogK_exact : logRed q11EdgeS001G031082E0LogArgument = q11EdgeS001G031082E0LogK := by
  have hBridge1 : q11EdgeS001G031082E0LogArgument = N3.frac (232175424217188365555431692158910389867281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11238110956173343432896282911468079139121 : Int) * 232175424217188365555431692158910389867281 + (-64838963359682917852019593010740383691117 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082E0LogArgument.num = (232175424217188365555431692158910389867281 : Int) ∧ q11EdgeS001G031082E0LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (11238110956173343432896282911468079139121) (-64838963359682917852019593010740383691117) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 232175424217188365555431692158910389867281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232175424217188365555431692158910389867281 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232175424217188365555431692158910389867281 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (232175424217188365555431692158910389867281 : Int) * 1 * (321931510739950635928635643876656200000000 : Int) = (232175424217188365555431692158910389867281 : Int) * 40241438842493829491079455484582025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082E0LogArgument / pow2z (3 : Int)) = N3.frac (232175424217188365555431692158910389867281) (321931510739950635928635643876656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (232175424217188365555431692158910389867281 : Int) * 3 ≤ (4 : Int) * 321931510739950635928635643876656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591199770308237447048247499029893630398157 rfl
  have hBridge42 : (q11EdgeS001G031082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (321931510739950635928635643876656200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321931510739950635928635643876656199999999 rfl
  have hInt45 : (2 : Int) * 321931510739950635928635643876656200000000 ≤ (232175424217188365555431692158910389867281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52663251171663824809023788723418769601843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G031082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232175424217188365555431692158910389867281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G031082E0LogDown_exact : rdn (q11EdgeS001G031082E0LogArgument / pow2z q11EdgeS001G031082E0LogK) = q11EdgeS001G031082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G031082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogArgument = N3.frac (232175424217188365555431692158910389867281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321931510739950635928635643876656200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232175424217188365555431692158910389867281 : Int) * 1 * (321931510739950635928635643876656200000000 : Int) = (232175424217188365555431692158910389867281 : Int) * 40241438842493829491079455484582025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E0LogArgument / pow2z q11EdgeS001G031082E0LogK) = N3.frac (232175424217188365555431692158910389867281) (321931510739950635928635643876656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (321931510739950635928635643876656200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792962385147 : Int) * 321931510739950635928635643876656200000000 ≤ (232175424217188365555431692158910389867281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295807242851276758068312598587447513197056 rfl
  have hInt18 : (232175424217188365555431692158910389867281 : Int) * 1099511627776 < ((792962385147 : Int)+1) * 321931510739950635928635643876656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26124267888673877860323045289208686802943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082E0LogArgument / pow2z q11EdgeS001G031082E0LogK)) = N3.frac (792962385147) 1099511627776 := root129_rdn_cert (792962385147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082E0LogDown = N3.frac (792962385147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792962385147 : Int) * 1099511627776 = (792962385147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082E0LogArgument / pow2z q11EdgeS001G031082E0LogK)) = q11EdgeS001G031082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082E0LogUp_exact : rup (q11EdgeS001G031082E0LogArgument / pow2z q11EdgeS001G031082E0LogK) = q11EdgeS001G031082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G031082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogArgument = N3.frac (232175424217188365555431692158910389867281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321931510739950635928635643876656200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232175424217188365555431692158910389867281 : Int) * 1 * (321931510739950635928635643876656200000000 : Int) = (232175424217188365555431692158910389867281 : Int) * 40241438842493829491079455484582025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E0LogArgument / pow2z q11EdgeS001G031082E0LogK) = N3.frac (232175424217188365555431692158910389867281) (321931510739950635928635643876656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (321931510739950635928635643876656200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792962385148 : Int)-1) * 321931510739950635928635643876656200000000 < (232175424217188365555431692158910389867281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295807242851276758068312598587447513197055 rfl
  have hInt18 : (232175424217188365555431692158910389867281 : Int) * 1099511627776 ≤ (792962385148 : Int) * 321931510739950635928635643876656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26124267888673877860323045289208686802944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082E0LogArgument / pow2z q11EdgeS001G031082E0LogK)) = N3.frac (792962385148) 1099511627776 := root129_rup_cert (792962385148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082E0LogUp = N3.frac (198240596287) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792962385148 : Int) * 274877906944 = (198240596287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082E0LogArgument / pow2z q11EdgeS001G031082E0LogK)) = q11EdgeS001G031082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082E0LogY_exact : logCoordinate q11EdgeS001G031082E0LogDown = q11EdgeS001G031082E0LogY := by
  have hBridge1 : q11EdgeS001G031082E0LogDown = N3.frac (792962385147) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((792962385147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306549242629 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082E0LogDown - (1 : Rat)) = N3.frac (-306549242629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((792962385147 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892474012923 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082E0LogDown + (1 : Rat)) = N3.frac (1892474012923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306549242629 : Int) * 1099511627776 * (1892474012923 : Int) = (-306549242629 : Int) * 1099511627776 * (1892474012923 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082E0LogDown - (1 : Rat)) / (q11EdgeS001G031082E0LogDown + (1 : Rat))) = N3.frac (-306549242629) (1892474012923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082E0LogDown = ((q11EdgeS001G031082E0LogDown - (1 : Rat)) / (q11EdgeS001G031082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082E0LogDown = N3.frac (-306549242629) (1892474012923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt23 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306549242629 : Int) * 1892474012923 = (-306549242629 : Int) * 1892474012923 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082E0LogDown = q11EdgeS001G031082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082E0LogH0 : Rat := ((294270526959073719827195062431525496204987834188765932898379597365183117545277595377399497635308371913856884164607114762828436 : Rat) / 291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255)
def q11EdgeS001G031082E0LogH1 : Rat := ((27582651539901913107598906213517687497843204893624985914868344872890223217372226548523907685963563941 : Rat) / 81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095)
def q11EdgeS001G031082E0LogH2 : Rat := ((4634953844397661061097403814480888082497855310981567132603112891306931237536 : Rat) / 22739700811769963948561028279713401074468883252326657325762647776484141374055)
def q11EdgeS001G031082E0LogH3 : Rat := ((1296328553893347745575301138074693580414117231545215 : Rat) / 8889000546124630616682342476566099446675709271869413)
def q11EdgeS001G031082E0LogH4 : Rat := ((40241788728885436478527988 : Rat) / 354564331069299433929388971)
def q11EdgeS001G031082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082E0LogP1 : Rat := ((93972438156413510831641 : Rat) / 3581457889588883171003929)
def q11EdgeS001G031082E0LogP2 : Rat := ((8830819133060961922442610992195876431446752881 : Rat) / 12826840614898456878329498523183404684957733437041)
def q11EdgeS001G031082E0LogP3 : Rat := ((829853604852044418598392422925793474805826323740725745544631322707721 : Rat) / 45938789518727199896082885413562426413068451014801327930833631871685134089)
def q11EdgeS001G031082E0LogP4 : Rat := ((77983366560835559111185058844706817466808576170398953125872096716072850384938083558681800161 : Rat) / 164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681)
def q11EdgeS001G031082E0LogP5 : Rat := ((7328287091367044957022256332223343560819177745624753339714531258251041771255694520521602976424966603126266077694201 : Rat) / 589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649)
def q11EdgeS001G031082E0LogP6 : Rat := ((688657005485933079809900852807196451067504958581881633251893338663145735586030330218530980494118634874536344102413387628651732175193013841 : Rat) / 2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921)
theorem q11EdgeS001G031082E0LogH6_exact : hsum (q11EdgeS001G031082E0LogY ^ 2) 6 0 = q11EdgeS001G031082E0LogH6 := by
  have hBridge1 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt2 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge6 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge8 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082E0LogH5_exact : hsum (q11EdgeS001G031082E0LogY ^ 2) 5 1 = q11EdgeS001G031082E0LogH5 := by
  have hBridge1 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt2 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge6 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge8 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93972438156413510831641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3581457889588883171003929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH6)) = q11EdgeS001G031082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 5 0 q11EdgeS001G031082E0LogH6 q11EdgeS001G031082E0LogH5 q11EdgeS001G031082E0LogH6_exact hBridge32
theorem q11EdgeS001G031082E0LogH4_exact : hsum (q11EdgeS001G031082E0LogY ^ 2) 4 2 = q11EdgeS001G031082E0LogH4 := by
  have hBridge1 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt2 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge6 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge8 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogH4 = N3.frac (40241788728885436478527988) (354564331069299433929388971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39396036785477714881043219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93972438156413510831641 : Int) * (1 : Int) * (39396036785477714881043219 : Int) = (93972438156413510831641 : Int) * 3581457889588883171003929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH5) = N3.frac (93972438156413510831641) (39396036785477714881043219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39396036785477714881043219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354564331069299433929388971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39396036785477714881043219 + (93972438156413510831641 : Int) * 9) * (354564331069299433929388971 : Int) = (40241788728885436478527988 : Int) * 9 * 39396036785477714881043219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH5)) = N3.frac (40241788728885436478527988) (354564331069299433929388971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354564331069299433929388971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354564331069299433929388971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40241788728885436478527988 : Int) * 354564331069299433929388971 = (40241788728885436478527988 : Int) * 354564331069299433929388971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH5)) = q11EdgeS001G031082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 4 1 q11EdgeS001G031082E0LogH5 q11EdgeS001G031082E0LogH4 q11EdgeS001G031082E0LogH5_exact hBridge32
theorem q11EdgeS001G031082E0LogH3_exact : hsum (q11EdgeS001G031082E0LogY ^ 2) 3 3 = q11EdgeS001G031082E0LogH3 := by
  have hBridge1 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt2 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge6 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge8 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogH3 = N3.frac (1296328553893347745575301138074693580414117231545215) (8889000546124630616682342476566099446675709271869413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E0LogH4 = N3.frac (40241788728885436478527988) (354564331069299433929388971) := rfl
  have hInt19 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354564331069299433929388971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1269857220874947230954620353795157063810815610267059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93972438156413510831641 : Int) * (40241788728885436478527988 : Int) * (1269857220874947230954620353795157063810815610267059 : Int) = (3781619002628644945811540611362359514757374468308 : Int) * 3581457889588883171003929 * 354564331069299433929388971 := rfl
  have hBridge23 : ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH4) = N3.frac (3781619002628644945811540611362359514757374468308) (1269857220874947230954620353795157063810815610267059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1269857220874947230954620353795157063810815610267059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8889000546124630616682342476566099446675709271869413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1269857220874947230954620353795157063810815610267059 + (3781619002628644945811540611362359514757374468308 : Int) * 7) * (8889000546124630616682342476566099446675709271869413 : Int) = (1296328553893347745575301138074693580414117231545215 : Int) * 7 * 1269857220874947230954620353795157063810815610267059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH4)) = N3.frac (1296328553893347745575301138074693580414117231545215) (8889000546124630616682342476566099446675709271869413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8889000546124630616682342476566099446675709271869413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8889000546124630616682342476566099446675709271869413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1296328553893347745575301138074693580414117231545215 : Int) * 8889000546124630616682342476566099446675709271869413 = (1296328553893347745575301138074693580414117231545215 : Int) * 8889000546124630616682342476566099446675709271869413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH4)) = q11EdgeS001G031082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 3 2 q11EdgeS001G031082E0LogH4 q11EdgeS001G031082E0LogH3 q11EdgeS001G031082E0LogH4_exact hBridge32
theorem q11EdgeS001G031082E0LogH2_exact : hsum (q11EdgeS001G031082E0LogY ^ 2) 2 4 = q11EdgeS001G031082E0LogH2 := by
  have hBridge1 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt2 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge6 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge8 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogH2 = N3.frac (4634953844397661061097403814480888082497855310981567132603112891306931237536) (22739700811769963948561028279713401074468883252326657325762647776484141374055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E0LogH3 = N3.frac (1296328553893347745575301138074693580414117231545215) (8889000546124630616682342476566099446675709271869413) := rfl
  have hInt19 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8889000546124630616682342476566099446675709271869413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4547940162353992789712205655942680214893776650465331465152529555296828274811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93972438156413510831641 : Int) * (1296328553893347745575301138074693580414117231545215 : Int) * (4547940162353992789712205655942680214893776650465331465152529555296828274811 : Int) = (17402736408733654277039631707641573520815732103247133490116667202020592545 : Int) * 3581457889588883171003929 * 8889000546124630616682342476566099446675709271869413 := rfl
  have hBridge23 : ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH3) = N3.frac (17402736408733654277039631707641573520815732103247133490116667202020592545) (4547940162353992789712205655942680214893776650465331465152529555296828274811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4547940162353992789712205655942680214893776650465331465152529555296828274811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22739700811769963948561028279713401074468883252326657325762647776484141374055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4547940162353992789712205655942680214893776650465331465152529555296828274811 + (17402736408733654277039631707641573520815732103247133490116667202020592545 : Int) * 5) * (22739700811769963948561028279713401074468883252326657325762647776484141374055 : Int) = (4634953844397661061097403814480888082497855310981567132603112891306931237536 : Int) * 5 * 4547940162353992789712205655942680214893776650465331465152529555296828274811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH3)) = N3.frac (4634953844397661061097403814480888082497855310981567132603112891306931237536) (22739700811769963948561028279713401074468883252326657325762647776484141374055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22739700811769963948561028279713401074468883252326657325762647776484141374055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22739700811769963948561028279713401074468883252326657325762647776484141374055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4634953844397661061097403814480888082497855310981567132603112891306931237536 : Int) * 22739700811769963948561028279713401074468883252326657325762647776484141374055 = (4634953844397661061097403814480888082497855310981567132603112891306931237536 : Int) * 22739700811769963948561028279713401074468883252326657325762647776484141374055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH3)) = q11EdgeS001G031082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 2 3 q11EdgeS001G031082E0LogH3 q11EdgeS001G031082E0LogH2 q11EdgeS001G031082E0LogH3_exact hBridge32
theorem q11EdgeS001G031082E0LogH1_exact : hsum (q11EdgeS001G031082E0LogY ^ 2) 1 5 = q11EdgeS001G031082E0LogH1 := by
  have hBridge1 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt2 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge6 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge8 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogH1 = N3.frac (27582651539901913107598906213517687497843204893624985914868344872890223217372226548523907685963563941) (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E0LogH2 = N3.frac (4634953844397661061097403814480888082497855310981567132603112891306931237536) (22739700811769963948561028279713401074468883252326657325762647776484141374055) := rfl
  have hInt19 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22739700811769963948561028279713401074468883252326657325762647776484141374055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93972438156413510831641 : Int) * (4634953844397661061097403814480888082497855310981567132603112891306931237536 : Int) * (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 : Int) = (435557913500490254753839644382553382539919131923545398990751153976451130670366042999037112675676576 : Int) * 3581457889588883171003929 * 22739700811769963948561028279713401074468883252326657325762647776484141374055 := rfl
  have hBridge23 : ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH2) = N3.frac (435557913500490254753839644382553382539919131923545398990751153976451130670366042999037112675676576) (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 + (435557913500490254753839644382553382539919131923545398990751153976451130670366042999037112675676576 : Int) * 3) * (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 : Int) = (27582651539901913107598906213517687497843204893624985914868344872890223217372226548523907685963563941 : Int) * 3 * 81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH2)) = N3.frac (27582651539901913107598906213517687497843204893624985914868344872890223217372226548523907685963563941) (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27582651539901913107598906213517687497843204893624985914868344872890223217372226548523907685963563941 : Int) * 81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 = (27582651539901913107598906213517687497843204893624985914868344872890223217372226548523907685963563941 : Int) * 81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH2)) = q11EdgeS001G031082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 1 4 q11EdgeS001G031082E0LogH2 q11EdgeS001G031082E0LogH1 q11EdgeS001G031082E0LogH2_exact hBridge32
theorem q11EdgeS001G031082E0LogH0_exact : hsum (q11EdgeS001G031082E0LogY ^ 2) 0 6 = q11EdgeS001G031082E0LogH0 := by
  have hBridge1 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt2 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge6 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge8 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E0LogH0 = N3.frac (294270526959073719827195062431525496204987834188765932898379597365183117545277595377399497635308371913856884164607114762828436) (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E0LogH1 = N3.frac (27582651539901913107598906213517687497843204893624985914868344872890223217372226548523907685963563941) (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095) := rfl
  have hInt19 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93972438156413510831641 : Int) * (27582651539901913107598906213517687497843204893624985914868344872890223217372226548523907685963563941 : Int) * (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 : Int) = (2592009016023336420987052737187725162028218616524306839590720248314590302786960938801097964225400061823168037983667189457181 : Int) * 3581457889588883171003929 * 81441280879204268558535199707405402345909857285104321547632781156741316260105581516574611719863662095 := rfl
  have hBridge23 : ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH1) = N3.frac (2592009016023336420987052737187725162028218616524306839590720248314590302786960938801097964225400061823168037983667189457181) (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 + (2592009016023336420987052737187725162028218616524306839590720248314590302786960938801097964225400061823168037983667189457181 : Int) * 1) * (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 : Int) = (294270526959073719827195062431525496204987834188765932898379597365183117545277595377399497635308371913856884164607114762828436 : Int) * 1 * 291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH1)) = N3.frac (294270526959073719827195062431525496204987834188765932898379597365183117545277595377399497635308371913856884164607114762828436) (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294270526959073719827195062431525496204987834188765932898379597365183117545277595377399497635308371913856884164607114762828436 : Int) * 291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 = (294270526959073719827195062431525496204987834188765932898379597365183117545277595377399497635308371913856884164607114762828436 : Int) * 291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082E0LogY ^ 2) * q11EdgeS001G031082E0LogH1)) = q11EdgeS001G031082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 0 5 q11EdgeS001G031082E0LogH1 q11EdgeS001G031082E0LogH0 q11EdgeS001G031082E0LogH1_exact hBridge32
theorem q11EdgeS001G031082E0LogP0_exact : (q11EdgeS001G031082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082E0LogP0 := by
  have hBridge1 : q11EdgeS001G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082E0LogP1_exact : (q11EdgeS001G031082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082E0LogP1 := by
  have hBridge1 : q11EdgeS001G031082E0LogP1 = N3.frac (93972438156413510831641) (3581457889588883171003929) := rfl
  have hBridge2 : q11EdgeS001G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt4 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge8 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge10 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93972438156413510831641 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1 * 3581457889588883171003929 := rfl
  have hBridge15 : (q11EdgeS001G031082E0LogP0 * (q11EdgeS001G031082E0LogY ^ 2)) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93972438156413510831641 : Int) * 3581457889588883171003929 = (93972438156413510831641 : Int) * 3581457889588883171003929 := rfl
  have hBridge19 : (q11EdgeS001G031082E0LogP0 * (q11EdgeS001G031082E0LogY ^ 2)) = q11EdgeS001G031082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 0 q11EdgeS001G031082E0LogP0 q11EdgeS001G031082E0LogP1 q11EdgeS001G031082E0LogP0_exact hBridge19
theorem q11EdgeS001G031082E0LogP2_exact : (q11EdgeS001G031082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082E0LogP2 := by
  have hBridge1 : q11EdgeS001G031082E0LogP2 = N3.frac (8830819133060961922442610992195876431446752881) (12826840614898456878329498523183404684957733437041) := rfl
  have hBridge2 : q11EdgeS001G031082E0LogP1 = N3.frac (93972438156413510831641) (3581457889588883171003929) := rfl
  have hBridge3 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt4 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge8 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge10 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge9.trans hBridge8
  have hInt11 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12826840614898456878329498523183404684957733437041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93972438156413510831641 : Int) * (93972438156413510831641 : Int) * (12826840614898456878329498523183404684957733437041 : Int) = (8830819133060961922442610992195876431446752881 : Int) * 3581457889588883171003929 * 3581457889588883171003929 := rfl
  have hBridge15 : (q11EdgeS001G031082E0LogP1 * (q11EdgeS001G031082E0LogY ^ 2)) = N3.frac (8830819133060961922442610992195876431446752881) (12826840614898456878329498523183404684957733437041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12826840614898456878329498523183404684957733437041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12826840614898456878329498523183404684957733437041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8830819133060961922442610992195876431446752881 : Int) * 12826840614898456878329498523183404684957733437041 = (8830819133060961922442610992195876431446752881 : Int) * 12826840614898456878329498523183404684957733437041 := rfl
  have hBridge19 : (q11EdgeS001G031082E0LogP1 * (q11EdgeS001G031082E0LogY ^ 2)) = q11EdgeS001G031082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 1 q11EdgeS001G031082E0LogP1 q11EdgeS001G031082E0LogP2 q11EdgeS001G031082E0LogP1_exact hBridge19
theorem q11EdgeS001G031082E0LogP3_exact : (q11EdgeS001G031082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082E0LogP3 := by
  have hBridge1 : q11EdgeS001G031082E0LogP3 = N3.frac (829853604852044418598392422925793474805826323740725745544631322707721) (45938789518727199896082885413562426413068451014801327930833631871685134089) := rfl
  have hBridge2 : q11EdgeS001G031082E0LogP2 = N3.frac (8830819133060961922442610992195876431446752881) (12826840614898456878329498523183404684957733437041) := rfl
  have hBridge3 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt4 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge8 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge10 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge9.trans hBridge8
  have hInt11 : (12826840614898456878329498523183404684957733437041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45938789518727199896082885413562426413068451014801327930833631871685134089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8830819133060961922442610992195876431446752881 : Int) * (93972438156413510831641 : Int) * (45938789518727199896082885413562426413068451014801327930833631871685134089 : Int) = (829853604852044418598392422925793474805826323740725745544631322707721 : Int) * 12826840614898456878329498523183404684957733437041 * 3581457889588883171003929 := rfl
  have hBridge15 : (q11EdgeS001G031082E0LogP2 * (q11EdgeS001G031082E0LogY ^ 2)) = N3.frac (829853604852044418598392422925793474805826323740725745544631322707721) (45938789518727199896082885413562426413068451014801327930833631871685134089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45938789518727199896082885413562426413068451014801327930833631871685134089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45938789518727199896082885413562426413068451014801327930833631871685134089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (829853604852044418598392422925793474805826323740725745544631322707721 : Int) * 45938789518727199896082885413562426413068451014801327930833631871685134089 = (829853604852044418598392422925793474805826323740725745544631322707721 : Int) * 45938789518727199896082885413562426413068451014801327930833631871685134089 := rfl
  have hBridge19 : (q11EdgeS001G031082E0LogP2 * (q11EdgeS001G031082E0LogY ^ 2)) = q11EdgeS001G031082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 2 q11EdgeS001G031082E0LogP2 q11EdgeS001G031082E0LogP3 q11EdgeS001G031082E0LogP2_exact hBridge19
theorem q11EdgeS001G031082E0LogP4_exact : (q11EdgeS001G031082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082E0LogP4 := by
  have hBridge1 : q11EdgeS001G031082E0LogP4 = N3.frac (77983366560835559111185058844706817466808576170398953125872096716072850384938083558681800161) (164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681) := rfl
  have hBridge2 : q11EdgeS001G031082E0LogP3 = N3.frac (829853604852044418598392422925793474805826323740725745544631322707721) (45938789518727199896082885413562426413068451014801327930833631871685134089) := rfl
  have hBridge3 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt4 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge8 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge10 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge9.trans hBridge8
  have hInt11 : (45938789518727199896082885413562426413068451014801327930833631871685134089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (829853604852044418598392422925793474805826323740725745544631322707721 : Int) * (93972438156413510831641 : Int) * (164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681 : Int) = (77983366560835559111185058844706817466808576170398953125872096716072850384938083558681800161 : Int) * 45938789518727199896082885413562426413068451014801327930833631871685134089 * 3581457889588883171003929 := rfl
  have hBridge15 : (q11EdgeS001G031082E0LogP3 * (q11EdgeS001G031082E0LogY ^ 2)) = N3.frac (77983366560835559111185058844706817466808576170398953125872096716072850384938083558681800161) (164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77983366560835559111185058844706817466808576170398953125872096716072850384938083558681800161 : Int) * 164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681 = (77983366560835559111185058844706817466808576170398953125872096716072850384938083558681800161 : Int) * 164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681 := rfl
  have hBridge19 : (q11EdgeS001G031082E0LogP3 * (q11EdgeS001G031082E0LogY ^ 2)) = q11EdgeS001G031082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 3 q11EdgeS001G031082E0LogP3 q11EdgeS001G031082E0LogP4 q11EdgeS001G031082E0LogP3_exact hBridge19
theorem q11EdgeS001G031082E0LogP5_exact : (q11EdgeS001G031082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082E0LogP5 := by
  have hBridge1 : q11EdgeS001G031082E0LogP5 = N3.frac (7328287091367044957022256332223343560819177745624753339714531258251041771255694520521602976424966603126266077694201) (589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649) := rfl
  have hBridge2 : q11EdgeS001G031082E0LogP4 = N3.frac (77983366560835559111185058844706817466808576170398953125872096716072850384938083558681800161) (164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681) := rfl
  have hBridge3 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt4 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge8 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge10 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge9.trans hBridge8
  have hInt11 : (164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77983366560835559111185058844706817466808576170398953125872096716072850384938083558681800161 : Int) * (93972438156413510831641 : Int) * (589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649 : Int) = (7328287091367044957022256332223343560819177745624753339714531258251041771255694520521602976424966603126266077694201 : Int) * 164527840160008623350576161025061418880625974313342063732591477084325891434556730336514367110835681 * 3581457889588883171003929 := rfl
  have hBridge15 : (q11EdgeS001G031082E0LogP4 * (q11EdgeS001G031082E0LogY ^ 2)) = N3.frac (7328287091367044957022256332223343560819177745624753339714531258251041771255694520521602976424966603126266077694201) (589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7328287091367044957022256332223343560819177745624753339714531258251041771255694520521602976424966603126266077694201 : Int) * 589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649 = (7328287091367044957022256332223343560819177745624753339714531258251041771255694520521602976424966603126266077694201 : Int) * 589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649 := rfl
  have hBridge19 : (q11EdgeS001G031082E0LogP4 * (q11EdgeS001G031082E0LogY ^ 2)) = q11EdgeS001G031082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 4 q11EdgeS001G031082E0LogP4 q11EdgeS001G031082E0LogP5 q11EdgeS001G031082E0LogP4_exact hBridge19
theorem q11EdgeS001G031082E0LogP6_exact : (q11EdgeS001G031082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082E0LogP6 := by
  have hBridge1 : q11EdgeS001G031082E0LogP6 = N3.frac (688657005485933079809900852807196451067504958581881633251893338663145735586030330218530980494118634874536344102413387628651732175193013841) (2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921) := rfl
  have hBridge2 : q11EdgeS001G031082E0LogP5 = N3.frac (7328287091367044957022256332223343560819177745624753339714531258251041771255694520521602976424966603126266077694201) (589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649) := rfl
  have hBridge3 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hInt4 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge8 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge10 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge9.trans hBridge8
  have hInt11 : (589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7328287091367044957022256332223343560819177745624753339714531258251041771255694520521602976424966603126266077694201 : Int) * (93972438156413510831641 : Int) * (2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921 : Int) = (688657005485933079809900852807196451067504958581881633251893338663145735586030330218530980494118634874536344102413387628651732175193013841 : Int) * 589249531198081582638804059988561153622140637519680052644017933569431368166647746340602827618349438084916598235602924390649 * 3581457889588883171003929 := rfl
  have hBridge15 : (q11EdgeS001G031082E0LogP5 * (q11EdgeS001G031082E0LogY ^ 2)) = N3.frac (688657005485933079809900852807196451067504958581881633251893338663145735586030330218530980494118634874536344102413387628651732175193013841) (2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (688657005485933079809900852807196451067504958581881633251893338663145735586030330218530980494118634874536344102413387628651732175193013841 : Int) * 2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921 = (688657005485933079809900852807196451067504958581881633251893338663145735586030330218530980494118634874536344102413387628651732175193013841 : Int) * 2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921 := rfl
  have hBridge19 : (q11EdgeS001G031082E0LogP5 * (q11EdgeS001G031082E0LogY ^ 2)) = q11EdgeS001G031082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0LogY ^ 2) 5 q11EdgeS001G031082E0LogP5 q11EdgeS001G031082E0LogP6 q11EdgeS001G031082E0LogP5_exact hBridge19
def q11EdgeS001G031082E0LogPositive : QI := ⟨((1926999618151 : Rat) / 1099511627776), ((1926999618393 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082E0LogPositive_exact : logPos q11EdgeS001G031082E0LogArgument q11EdgeS001G031082E0LogK = q11EdgeS001G031082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082E0LogArgument q11EdgeS001G031082E0LogK q11EdgeS001G031082E0LogDown q11EdgeS001G031082E0LogUp q11EdgeS001G031082E0LogY q11EdgeS001G031082E0LogH0 q11EdgeS001G031082E0LogP6 q11EdgeS001G031082E0LogPositive
    q11EdgeS001G031082E0LogDown_exact q11EdgeS001G031082E0LogUp_exact q11EdgeS001G031082E0LogY_exact q11EdgeS001G031082E0LogH0_exact q11EdgeS001G031082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E0LogDown = N3.frac (792962385147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082E0LogUp = N3.frac (198240596287) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G031082E0LogY = N3.frac (-306549242629) (1892474012923) := rfl
  have hBridge7 : q11EdgeS001G031082E0LogH0 = N3.frac (294270526959073719827195062431525496204987834188765932898379597365183117545277595377399497635308371913856884164607114762828436) (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255) := rfl
  have hBridge8 : q11EdgeS001G031082E0LogP6 = N3.frac (688657005485933079809900852807196451067504958581881633251893338663145735586030330218530980494118634874536344102413387628651732175193013841) (2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (792962385147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792962385146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892474012923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892474012922 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306549242629 : Int) * 1 < (0 : Int) * 1892474012923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306549242628 rfl
  have hBridge16 : q11EdgeS001G031082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082E0LogY) = N3.frac (306549242629) (1892474012923) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306549242629) (1892474012923))
  have hInt18 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306549242629 : Int) * (294270526959073719827195062431525496204987834188765932898379597365183117545277595377399497635308371913856884164607114762828436 : Int) * (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 : Int) = (-90208407167340775292404387145832512034742434302725229350154900393642848617401928478504127423668857859055883070958094397889942017664598244 : Int) * 1892474012923 * 291678517943050383406208009694337771042959615572241626058788877116868527242490634438598399671082971852033716126623447573371255 := rfl
  have hBridge22 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0) = N3.frac (-90208407167340775292404387145832512034742434302725229350154900393642848617401928478504127423668857859055883070958094397889942017664598244) (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90208407167340775292404387145832512034742434302725229350154900393642848617401928478504127423668857859055883070958094397889942017664598244 : Int) * (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 : Int) = (-180416814334681550584808774291665024069484868605450458700309800787285697234803856957008254847337715718111766141916188795779884035329196488 : Int) * 1 * 551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) = N3.frac (-180416814334681550584808774291665024069484868605450458700309800787285697234803856957008254847337715718111766141916188795779884035329196488) (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3993824891369302376819265903815447731187349327774361235121175617538497593740105655067718282764198268845014346276272850589041621754991606752567748245603673759083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306549242629 : Int) * (688657005485933079809900852807196451067504958581881633251893338663145735586030330218530980494118634874536344102413387628651732175193013841 : Int) * (3993824891369302376819265903815447731187349327774361235121175617538497593740105655067718282764198268845014346276272850589041621754991606752567748245603673759083 : Int) = (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989 : Int) * 1892474012923 * 2110372382445920038251855111080376338430882488336466888500985491710988940592576477029461155140029274362773826053169922812110871406467309757909859921 := rfl
  have hBridge32 : ((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) = N3.frac (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989) (3993824891369302376819265903815447731187349327774361235121175617538497593740105655067718282764198268845014346276272850589041621754991606752567748245603673759083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892474012923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306549242629 : Int) * (-306549242629 : Int) * (3581457889588883171003929 : Int) = (93972438156413510831641 : Int) * 1892474012923 * 1892474012923 := rfl
  have hBridge37 : (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) = N3.frac (93972438156413510831641) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082E0LogY ^ 2) = (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogY) := pow_two q11EdgeS001G031082E0LogY
  have hBridge39 : (q11EdgeS001G031082E0LogY ^ 2) = N3.frac (93972438156413510831641) (3581457889588883171003929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3581457889588883171003929 - (93972438156413510831641 : Int) * 1) * (3581457889588883171003929 : Int) = (3487485451432469660172288 : Int) * 1 * 3581457889588883171003929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2)) = N3.frac (3487485451432469660172288) (3581457889588883171003929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3993824891369302376819265903815447731187349327774361235121175617538497593740105655067718282764198268845014346276272850589041621754991606752567748245603673759083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3581457889588883171003929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3889032520725282719579369879261439717531283166182678161833706512823403689811807133204911932557684675949243933201954894123086335273388332653835742432081819467776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3487485451432469660172288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989 : Int) * 3581457889588883171003929 * (3889032520725282719579369879261439717531283166182678161833706512823403689811807133204911932557684675949243933201954894123086335273388332653835742432081819467776 : Int) = (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989 : Int) * 3993824891369302376819265903815447731187349327774361235121175617538497593740105655067718282764198268845014346276272850589041621754991606752567748245603673759083 * (3487485451432469660172288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))) = N3.frac (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989) (3889032520725282719579369879261439717531283166182678161833706512823403689811807133204911932557684675949243933201954894123086335273388332653835742432081819467776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3889032520725282719579369879261439717531283166182678161833706512823403689811807133204911932557684675949243933201954894123086335273388332653835742432081819467776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989 : Int) * (1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888 : Int) = (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989 : Int) * 1 * 3889032520725282719579369879261439717531283166182678161833706512823403689811807133204911932557684675949243933201954894123086335273388332653835742432081819467776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2)))) = N3.frac (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989) (1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G031082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G031082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G031082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198240596287 : Int) * 1099511627776 - (792962385147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G031082E0LogUp - q11EdgeS001G031082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792962385147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (792962385147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (792962385147 : Int) = (1 : Int) * 1099511627776 * (792962385147 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082E0LogUp - q11EdgeS001G031082E0LogDown) / q11EdgeS001G031082E0LogDown) = N3.frac (1) (792962385147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11883154924438363865381407964409954692456698563335961050047436566960400163313855129237230905037369843178245351450417732042763802224242127553386990764694448373760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-180416814334681550584808774291665024069484868605450458700309800787285697234803856957008254847337715718111766141916188795779884035329196488 : Int) * 1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888 - (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989 : Int) * 551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365) * (11883154924438363865381407964409954692456698563335961050047436566960400163313855129237230905037369843178245351450417732042763802224242127553386990764694448373760 : Int) = (-3883956885154266428367696637956263958792425605270025652816988226982546887965903012671932518186226548389195833070009500571578166015370295660451183860613026359467 : Int) * 551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 * 1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) = N3.frac (-3883956885154266428367696637956263958792425605270025652816988226982546887965903012671932518186226548389195833070009500571578166015370295660451183860613026359467) (11883154924438363865381407964409954692456698563335961050047436566960400163313855129237230905037369843178245351450417732042763802224242127553386990764694448373760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11883154924438363865381407964409954692456698563335961050047436566960400163313855129237230905037369843178245351450417732042763802224242127553386990764694448373760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1133265964931332003152981563988681287046117645581813912396186501213111893016229165004466143134819969480347190041581891254688625547813618426645945621938176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3883956885154266428367696637956263958792425605270025652816988226982546887965903012671932518186226548389195833070009500571578166015370295660451183860613026359467 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 11883154924438363865381407964409954692456698563335961050047436566960400163313855129237230905037369843178245351450417732042763802224242127553386990764694448373760) * (1133265964931332003152981563988681287046117645581813912396186501213111893016229165004466143134819969480347190041581891254688625547813618426645945621938176000000000000000000000 : Int) = (1986157332510011591528485465580302359606922020997709673808863886503745748490779488230207039603408518105622117748909994296443189701636266472715591928931422632842355059883263301 : Int) * 11883154924438363865381407964409954692456698563335961050047436566960400163313855129237230905037369843178245351450417732042763802224242127553386990764694448373760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) + ((q11EdgeS001G031082E0LogK : Rat) * L2.lo)) = N3.frac (1986157332510011591528485465580302359606922020997709673808863886503745748490779488230207039603408518105622117748909994296443189701636266472715591928931422632842355059883263301) (1133265964931332003152981563988681287046117645581813912396186501213111893016229165004466143134819969480347190041581891254688625547813618426645945621938176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-180416814334681550584808774291665024069484868605450458700309800787285697234803856957008254847337715718111766141916188795779884035329196488 : Int) * 1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888 + (211107283462867883729102517723627280635560303605977828555093445347477528598548691201113444131444839709664502722129354788633386798714369134850464227989 : Int) * 551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365) * (106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840 : Int) = (-34955611943166596674393802531405098679532829577518597478695332901782643003470598968207036631553560081043830129566990205709974467388660113085480049911966172156413 : Int) * 551994015335117818664320201696708288196680970708629511074058954990597308205997198473258536669140195022110900136847295827323005425546728365 * 1944516260362641359789684939630719858765641583091339080916853256411701844905903566602455966278842337974621966600977447061543167636694166326917871216040909733888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) = N3.frac (-34955611943166596674393802531405098679532829577518597478695332901782643003470598968207036631553560081043830129566990205709974467388660113085480049911966172156413) (106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792962385147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34955611943166596674393802531405098679532829577518597478695332901782643003470598968207036631553560081043830129566990205709974467388660113085480049911966172156413 : Int) * 792962385147 + (1 : Int) * 106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840) * (106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840 : Int) = (-34955611943031724710321863487197021101955045495959450096085464232909054207984132042624792199993864917563835880461409928349739455968250395238374413716554514141693 : Int) * 106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840 * 792962385147 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) + ((q11EdgeS001G031082E0LogUp - q11EdgeS001G031082E0LogDown) / q11EdgeS001G031082E0LogDown)) = N3.frac (-34955611943031724710321863487197021101955045495959450096085464232909054207984132042624792199993864917563835880461409928349739455968250395238374413716554514141693) (106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10199393684381988028376834075898131583415058810236325211565678510918007037146062485040195288213379725323124710374237021292197629930322565839813510597443584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34955611943031724710321863487197021101955045495959450096085464232909054207984132042624792199993864917563835880461409928349739455968250395238374413716554514141693 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840) * (10199393684381988028376834075898131583415058810236325211565678510918007037146062485040195288213379725323124710374237021292197629930322565839813510597443584000000000000000000000 : Int) = (17875415994817570253293975566619776895903491098840937353048901934628829184466586990096427266732996009037895722223852035398972123171969320510036570616857991048472302025331544211 : Int) * 106948394319945274788432671679689592232110287070023649450426929102643601469824696163135078145336328588604208163053759588384874220018179147980482916882250035363840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) + ((q11EdgeS001G031082E0LogUp - q11EdgeS001G031082E0LogDown) / q11EdgeS001G031082E0LogDown)) + ((q11EdgeS001G031082E0LogK : Rat) * L2.hi)) = N3.frac (17875415994817570253293975566619776895903491098840937353048901934628829184466586990096427266732996009037895722223852035398972123171969320510036570616857991048472302025331544211) (10199393684381988028376834075898131583415058810236325211565678510918007037146062485040195288213379725323124710374237021292197629930322565839813510597443584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1133265964931332003152981563988681287046117645581813912396186501213111893016229165004466143134819969480347190041581891254688625547813618426645945621938176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1926999618151 : Int) * 1133265964931332003152981563988681287046117645581813912396186501213111893016229165004466143134819969480347190041581891254688625547813618426645945621938176000000000000000000000 ≤ (1986157332510011591528485465580302359606922020997709673808863886503745748490779488230207039603408518105622117748909994296443189701636266472715591928931422632842355059883263301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1119601806512064288823855229752617061112853600055172480707889327626085821551345497432005919458033474218234418815739676915785219026459755727580846782472833489596788621313048576 rfl
  have hInt115 : (1986157332510011591528485465580302359606922020997709673808863886503745748490779488230207039603408518105622117748909994296443189701636266472715591928931422632842355059883263301 : Int) * 1099511627776 < ((1926999618151 : Int)+1) * 1133265964931332003152981563988681287046117645581813912396186501213111893016229165004466143134819969480347190041581891254688625547813618426645945621938176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13664158419267714329126334236064225933264045526641431688297173587026071464883667572460223676786495262112771225842214338903406521353862699065098839465342510403211378686951423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) + ((q11EdgeS001G031082E0LogK : Rat) * L2.lo))) = N3.frac (1926999618151) 1099511627776 := root129_rdn_cert (1926999618151 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10199393684381988028376834075898131583415058810236325211565678510918007037146062485040195288213379725323124710374237021292197629930322565839813510597443584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1926999618393 : Int)-1) * 10199393684381988028376834075898131583415058810236325211565678510918007037146062485040195288213379725323124710374237021292197629930322565839813510597443584000000000000000000000 < (17875415994817570253293975566619776895903491098840937353048901934628829184466586990096427266732996009037895722223852035398972123171969320510036570616857991048472302025331544211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147228324023969679681298982182960816089709932967807289585152808278658326183606079247789300317237427914426556271001143280334046736042382510667865590220789922187761516319604735 rfl
  have hInt119 : (17875415994817570253293975566619776895903491098840937353048901934628829184466586990096427266732996009037895722223852035398972123171969320510036570616857991048472302025331544211 : Int) * 1099511627776 ≤ (1926999618393 : Int) * 10199393684381988028376834075898131583415058810236325211565678510918007037146062485040195288213379725323124710374237021292197629930322565839813510597443584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9052165360358018348695535093715170767325348877268517921980525702639348710962456405792405987896142297408698154103235878011863583194280183329145645007222794077812238483680395264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) + ((q11EdgeS001G031082E0LogUp - q11EdgeS001G031082E0LogDown) / q11EdgeS001G031082E0LogDown)) + ((q11EdgeS001G031082E0LogK : Rat) * L2.hi))) = N3.frac (1926999618393) 1099511627776 := root129_rup_cert (1926999618393 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082E0LogPositive.lo = N3.frac (1926999618151) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G031082E0LogPositive.hi = N3.frac (1926999618393) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1926999618151 : Int) * 1099511627776 = (1926999618151 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) + ((q11EdgeS001G031082E0LogK : Rat) * L2.lo))) = q11EdgeS001G031082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1926999618393 : Int) * 1099511627776 = (1926999618393 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082E0LogY * q11EdgeS001G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E0LogY) * q11EdgeS001G031082E0LogP6) / ((1 : Rat) - (q11EdgeS001G031082E0LogY ^ 2))))) + ((q11EdgeS001G031082E0LogUp - q11EdgeS001G031082E0LogDown) / q11EdgeS001G031082E0LogDown)) + ((q11EdgeS001G031082E0LogK : Rat) * L2.hi))) = q11EdgeS001G031082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082E0LogValue : QI := ⟨((1926999618151 : Rat) / 1099511627776), ((1926999618393 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082E0LogValue_exact : logI q11EdgeS001G031082E0LogArgument = q11EdgeS001G031082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082E0LogArgument q11EdgeS001G031082E0LogK q11EdgeS001G031082E0LogPositive q11EdgeS001G031082E0LogValue q11EdgeS001G031082E0LogK_exact q11EdgeS001G031082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E0LogArgument = N3.frac (232175424217188365555431692158910389867281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (232175424217188365555431692158910389867281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232175424217188365555431692158910389867280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082E0LogPositive.lo = N3.frac (1926999618151) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G031082E0LogPositive.hi = N3.frac (1926999618393) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G031082E0LogValue.lo = N3.frac (1926999618151) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G031082E0LogValue.hi = N3.frac (1926999618393) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1926999618151 : Int) * 1099511627776 = (1926999618151 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G031082E0LogPositive.lo = q11EdgeS001G031082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1926999618393 : Int) * 1099511627776 = (1926999618393 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G031082E0LogPositive.hi = q11EdgeS001G031082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082E0AtanMagnitude : Rat := ((481189476109031650409 : Rat) / 25141843590000000000)
def q11EdgeS001G031082E0AtanReduced : Rat := ((25141843590000000000 : Rat) / 481189476109031650409)
def q11EdgeS001G031082E0AtanRatio : Rat := ((25141843590000000000 : Rat) / 481189476109031650409)
def q11EdgeS001G031082E0AtanDown : Rat := ((28724391059 : Rat) / 549755813888)
def q11EdgeS001G031082E0AtanUp : Rat := ((57448782119 : Rat) / 1099511627776)
def q11EdgeS001G031082E0AtanIndex : Nat := 0
theorem q11EdgeS001G031082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082E0AtanArgument = q11EdgeS001G031082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082E0AtanArgument = N3.frac (481189476109031650409) (25141843590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (0 : Int) * 25141843590000000000 ≤ (481189476109031650409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481189476109031650409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082E0AtanMagnitude = N3.frac (481189476109031650409) (25141843590000000000) := rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481189476109031650409 : Int) * 25141843590000000000 = (481189476109031650409 : Int) * 25141843590000000000 := rfl
  have hBridge11 : q11EdgeS001G031082E0AtanArgument = q11EdgeS001G031082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082E0AtanMagnitude = q11EdgeS001G031082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G031082E0AtanMagnitude = N3.frac (481189476109031650409) (25141843590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (1 : Int) * 25141843590000000000 < (481189476109031650409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456047632519031650408 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25141843590000000000 * (481189476109031650409 : Int) = (25141843590000000000 : Int) * 1 * (481189476109031650409 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082E0AtanMagnitude) = N3.frac (25141843590000000000) (481189476109031650409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082E0AtanReduced = N3.frac (25141843590000000000) (481189476109031650409) := rfl
  have hInt14 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25141843590000000000 : Int) * 481189476109031650409 = (25141843590000000000 : Int) * 481189476109031650409 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082E0AtanMagnitude) = q11EdgeS001G031082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082E0AtanIndex_exact : atIdx q11EdgeS001G031082E0AtanReduced = q11EdgeS001G031082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G031082E0AtanReduced = N3.frac (25141843590000000000) (481189476109031650409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481189476109031650409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481189476109031650408 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25141843590000000000 : Int) * 8 < (1 : Int) * 481189476109031650409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280054727389031650408 rfl
  have hBridge13 : q11EdgeS001G031082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082E0AtanIndex]
theorem q11EdgeS001G031082E0AtanRatio_exact : (q11EdgeS001G031082E0AtanReduced - (q11EdgeS001G031082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082E0AtanReduced * ((q11EdgeS001G031082E0AtanIndex : Rat) / 4)) = q11EdgeS001G031082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G031082E0AtanReduced = N3.frac (25141843590000000000) (481189476109031650409) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25141843590000000000 : Int) * 1 - (0 : Int) * 481189476109031650409) * (481189476109031650409 : Int) = (25141843590000000000 : Int) * 481189476109031650409 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082E0AtanReduced - ((q11EdgeS001G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (25141843590000000000) (481189476109031650409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25141843590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481189476109031650409 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082E0AtanReduced * ((q11EdgeS001G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082E0AtanReduced * ((q11EdgeS001G031082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25141843590000000000 : Int) * 1 * (481189476109031650409 : Int) = (25141843590000000000 : Int) * 481189476109031650409 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082E0AtanReduced - ((q11EdgeS001G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082E0AtanReduced * ((q11EdgeS001G031082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25141843590000000000) (481189476109031650409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082E0AtanRatio = N3.frac (25141843590000000000) (481189476109031650409) := rfl
  have hInt35 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481189476109031650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25141843590000000000 : Int) * 481189476109031650409 = (25141843590000000000 : Int) * 481189476109031650409 := rfl
  have hBridge38 : ((q11EdgeS001G031082E0AtanReduced - ((q11EdgeS001G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082E0AtanReduced * ((q11EdgeS001G031082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082E0AtanDown_exact : rdn q11EdgeS001G031082E0AtanRatio = q11EdgeS001G031082E0AtanDown := by
  have hBridge1 : q11EdgeS001G031082E0AtanRatio = N3.frac (25141843590000000000) (481189476109031650409) := rfl
  have hInt2 : 0 < (481189476109031650409 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57448782118 : Int) * 481189476109031650409 ≤ (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468165859527413413738 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 < ((57448782118 : Int)+1) * 481189476109031650409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13023616581618236670 rfl
  have hBridge5 : (rdn q11EdgeS001G031082E0AtanRatio) = N3.frac (57448782118) 1099511627776 := root129_rdn_cert (57448782118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57448782118 : Int) * 549755813888 = (28724391059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082E0AtanRatio) = q11EdgeS001G031082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082E0AtanUp_exact : rup q11EdgeS001G031082E0AtanRatio = q11EdgeS001G031082E0AtanUp := by
  have hBridge1 : q11EdgeS001G031082E0AtanRatio = N3.frac (25141843590000000000) (481189476109031650409) := rfl
  have hInt2 : 0 < (481189476109031650409 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57448782119 : Int)-1) * 481189476109031650409 < (25141843590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468165859527413413737 rfl
  have hInt4 : (25141843590000000000 : Int) * 1099511627776 ≤ (57448782119 : Int) * 481189476109031650409 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13023616581618236671 rfl
  have hBridge5 : (rup q11EdgeS001G031082E0AtanRatio) = N3.frac (57448782119) 1099511627776 := root129_rup_cert (57448782119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082E0AtanUp = N3.frac (57448782119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57448782119 : Int) * 1099511627776 = (57448782119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082E0AtanRatio) = q11EdgeS001G031082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082E0AtanH0 : Rat := ((1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G031082E0AtanH1 : Rat := ((1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G031082E0AtanH2 : Rat := ((2727773323801469804328625502191478913216526989086342766435550091723823931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G031082E0AtanH3 : Rat := ((9023882907212178618034564995263076462575771263279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G031082E0AtanH4 : Rat := ((3317120188164836998168655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G031082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082E0AtanP1 : Rat := ((825090641710359141481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G031082E0AtanP2 : Rat := ((680774567038012240274146068527623374873361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G031082E0AtanP3 : Rat := ((561700724377485427676863051502998589900518655622749547056987641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G031082E0AtanP4 : Rat := ((463454011125793021828108432603949673515995028819118707368510257901851231842787436321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G031082E0AtanP5 : Rat := ((382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G031082E0AtanP6 : Rat := ((315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G031082E0AtanH6_exact : hsum (-q11EdgeS001G031082E0AtanDown ^ 2) 6 0 = q11EdgeS001G031082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge8 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (-825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082E0AtanH5_exact : hsum (-q11EdgeS001G031082E0AtanDown ^ 2) 5 1 = q11EdgeS001G031082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge8 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (-825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-825090641710359141481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH6)) = q11EdgeS001G031082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E0AtanDown ^ 2) 5 0 q11EdgeS001G031082E0AtanH6 q11EdgeS001G031082E0AtanH5 q11EdgeS001G031082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf4e772c7d4f7107 : q11EdgeS001G031082E0AtanH4 = N3.frac (3317120188164836998168655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanH4_exact : hsum (-q11EdgeS001G031082E0AtanDown ^ 2) 4 2 = q11EdgeS001G031082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge8 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (-825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E0AtanH4 = N3.frac (3317120188164836998168655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf4e772c7d4f7107
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-825090641710359141481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-825090641710359141481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH5) = N3.frac (-825090641710359141481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-825090641710359141481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317120188164836998168655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH5)) = N3.frac (3317120188164836998168655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317120188164836998168655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317120188164836998168655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH5)) = q11EdgeS001G031082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E0AtanDown ^ 2) 4 1 q11EdgeS001G031082E0AtanH5 q11EdgeS001G031082E0AtanH4 q11EdgeS001G031082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b6a5daccbbc7dda : q11EdgeS001G031082E0AtanH3 = N3.frac (9023882907212178618034564995263076462575771263279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanH3_exact : hsum (-q11EdgeS001G031082E0AtanDown ^ 2) 3 3 = q11EdgeS001G031082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge8 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (-825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E0AtanH3 = N3.frac (9023882907212178618034564995263076462575771263279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6b6a5daccbbc7dda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E0AtanH4 = N3.frac (3317120188164836998168655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf4e772c7d4f7107
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-825090641710359141481 : Int) * (3317120188164836998168655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2736924824683312621533558166989245935044478055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH4) = N3.frac (-2736924824683312621533558166989245935044478055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2736924824683312621533558166989245935044478055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9023882907212178618034564995263076462575771263279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH4)) = N3.frac (9023882907212178618034564995263076462575771263279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9023882907212178618034564995263076462575771263279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9023882907212178618034564995263076462575771263279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH4)) = q11EdgeS001G031082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E0AtanDown ^ 2) 3 2 q11EdgeS001G031082E0AtanH4 q11EdgeS001G031082E0AtanH3 q11EdgeS001G031082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67a43a3a3e15acff : q11EdgeS001G031082E0AtanH2 = N3.frac (2727773323801469804328625502191478913216526989086342766435550091723823931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanH2_exact : hsum (-q11EdgeS001G031082E0AtanDown ^ 2) 2 4 = q11EdgeS001G031082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge8 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (-825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E0AtanH2 = N3.frac (2727773323801469804328625502191478913216526989086342766435550091723823931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_67a43a3a3e15acff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E0AtanH3 = N3.frac (9023882907212178618034564995263076462575771263279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6b6a5daccbbc7dda
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-825090641710359141481 : Int) * (9023882907212178618034564995263076462575771263279 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1063645905518691099107563854044633190822432778626061881761900180139457 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH3) = N3.frac (-1063645905518691099107563854044633190822432778626061881761900180139457) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1063645905518691099107563854044633190822432778626061881761900180139457 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2727773323801469804328625502191478913216526989086342766435550091723823931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH3)) = N3.frac (2727773323801469804328625502191478913216526989086342766435550091723823931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2727773323801469804328625502191478913216526989086342766435550091723823931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2727773323801469804328625502191478913216526989086342766435550091723823931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH3)) = q11EdgeS001G031082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E0AtanDown ^ 2) 2 3 q11EdgeS001G031082E0AtanH3 q11EdgeS001G031082E0AtanH2 q11EdgeS001G031082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a6cb478861db72b5 : q11EdgeS001G031082E0AtanH1 = N3.frac (1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanH1_exact : hsum (-q11EdgeS001G031082E0AtanDown ^ 2) 1 5 = q11EdgeS001G031082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge8 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (-825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E0AtanH1 = N3.frac (1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a6cb478861db72b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E0AtanH2 = N3.frac (2727773323801469804328625502191478913216526989086342766435550091723823931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_67a43a3a3e15acff
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-825090641710359141481 : Int) * (2727773323801469804328625502191478913216526989086342766435550091723823931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2250660242175753994046036103740941710573309070085257573731861614515270547874836141979562581811 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH2) = N3.frac (-2250660242175753994046036103740941710573309070085257573731861614515270547874836141979562581811) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2250660242175753994046036103740941710573309070085257573731861614515270547874836141979562581811 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH2)) = N3.frac (1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH2)) = q11EdgeS001G031082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E0AtanDown ^ 2) 1 4 q11EdgeS001G031082E0AtanH2 q11EdgeS001G031082E0AtanH1 q11EdgeS001G031082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0bcd83396b663782 : q11EdgeS001G031082E0AtanH0 = N3.frac (1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanH0_exact : hsum (-q11EdgeS001G031082E0AtanDown ^ 2) 0 6 = q11EdgeS001G031082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge8 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (-825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E0AtanH0 = N3.frac (1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bcd83396b663782
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E0AtanH1 = N3.frac (1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a6cb478861db72b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-825090641710359141481 : Int) * (1374459734003723322549620297950853194654451090105101098056197299677149787084178643365007720014029 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1134053863934181609236204488206685571749238322324168677187355874086999322568509079038703700055125877508691861715836949 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH1) = N3.frac (-1134053863934181609236204488206685571749238322324168677187355874086999322568509079038703700055125877508691861715836949) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1134053863934181609236204488206685571749238322324168677187355874086999322568509079038703700055125877508691861715836949 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH1)) = N3.frac (1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082E0AtanDown ^ 2)) * q11EdgeS001G031082E0AtanH1)) = q11EdgeS001G031082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E0AtanDown ^ 2) 0 5 q11EdgeS001G031082E0AtanH1 q11EdgeS001G031082E0AtanH0 q11EdgeS001G031082E0AtanH1_exact hBridge33
theorem q11EdgeS001G031082E0AtanP0_exact : (q11EdgeS001G031082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3405519304a5c56c : q11EdgeS001G031082E0AtanP1 = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanP1_exact : (q11EdgeS001G031082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G031082E0AtanP1 = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3405519304a5c56c
  have hBridge2 : q11EdgeS001G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge10 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (825090641710359141481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E0AtanP0 * (q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (825090641710359141481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (825090641710359141481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E0AtanP0 * (q11EdgeS001G031082E0AtanDown ^ 2)) = q11EdgeS001G031082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0AtanDown ^ 2) 0 q11EdgeS001G031082E0AtanP0 q11EdgeS001G031082E0AtanP1 q11EdgeS001G031082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8b5268ba586ca94 : q11EdgeS001G031082E0AtanP2 = N3.frac (680774567038012240274146068527623374873361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanP2_exact : (q11EdgeS001G031082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G031082E0AtanP2 = N3.frac (680774567038012240274146068527623374873361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c8b5268ba586ca94
  have hBridge2 : q11EdgeS001G031082E0AtanP1 = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3405519304a5c56c
  have hBridge3 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge10 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (825090641710359141481 : Int) * (825090641710359141481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (680774567038012240274146068527623374873361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E0AtanP1 * (q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (680774567038012240274146068527623374873361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (680774567038012240274146068527623374873361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (680774567038012240274146068527623374873361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E0AtanP1 * (q11EdgeS001G031082E0AtanDown ^ 2)) = q11EdgeS001G031082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0AtanDown ^ 2) 1 q11EdgeS001G031082E0AtanP1 q11EdgeS001G031082E0AtanP2 q11EdgeS001G031082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cdda04ce37464c91 : q11EdgeS001G031082E0AtanP3 = N3.frac (561700724377485427676863051502998589900518655622749547056987641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanP3_exact : (q11EdgeS001G031082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G031082E0AtanP3 = N3.frac (561700724377485427676863051502998589900518655622749547056987641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cdda04ce37464c91
  have hBridge2 : q11EdgeS001G031082E0AtanP2 = N3.frac (680774567038012240274146068527623374873361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c8b5268ba586ca94
  have hBridge3 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge10 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (680774567038012240274146068527623374873361 : Int) * (825090641710359141481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (561700724377485427676863051502998589900518655622749547056987641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E0AtanP2 * (q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (561700724377485427676863051502998589900518655622749547056987641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (561700724377485427676863051502998589900518655622749547056987641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (561700724377485427676863051502998589900518655622749547056987641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E0AtanP2 * (q11EdgeS001G031082E0AtanDown ^ 2)) = q11EdgeS001G031082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0AtanDown ^ 2) 2 q11EdgeS001G031082E0AtanP2 q11EdgeS001G031082E0AtanP3 q11EdgeS001G031082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7537688b30a571b4 : q11EdgeS001G031082E0AtanP4 = N3.frac (463454011125793021828108432603949673515995028819118707368510257901851231842787436321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanP4_exact : (q11EdgeS001G031082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G031082E0AtanP4 = N3.frac (463454011125793021828108432603949673515995028819118707368510257901851231842787436321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7537688b30a571b4
  have hBridge2 : q11EdgeS001G031082E0AtanP3 = N3.frac (561700724377485427676863051502998589900518655622749547056987641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cdda04ce37464c91
  have hBridge3 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge10 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (561700724377485427676863051502998589900518655622749547056987641 : Int) * (825090641710359141481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (463454011125793021828108432603949673515995028819118707368510257901851231842787436321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E0AtanP3 * (q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (463454011125793021828108432603949673515995028819118707368510257901851231842787436321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (463454011125793021828108432603949673515995028819118707368510257901851231842787436321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (463454011125793021828108432603949673515995028819118707368510257901851231842787436321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E0AtanP3 * (q11EdgeS001G031082E0AtanDown ^ 2)) = q11EdgeS001G031082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0AtanDown ^ 2) 3 q11EdgeS001G031082E0AtanP3 q11EdgeS001G031082E0AtanP4 q11EdgeS001G031082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_07af9134fc613799 : q11EdgeS001G031082E0AtanP5 = N3.frac (382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanP5_exact : (q11EdgeS001G031082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G031082E0AtanP5 = N3.frac (382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07af9134fc613799
  have hBridge2 : q11EdgeS001G031082E0AtanP4 = N3.frac (463454011125793021828108432603949673515995028819118707368510257901851231842787436321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7537688b30a571b4
  have hBridge3 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge10 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (463454011125793021828108432603949673515995028819118707368510257901851231842787436321 : Int) * (825090641710359141481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E0AtanP4 * (q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E0AtanP4 * (q11EdgeS001G031082E0AtanDown ^ 2)) = q11EdgeS001G031082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0AtanDown ^ 2) 4 q11EdgeS001G031082E0AtanP4 q11EdgeS001G031082E0AtanP5 q11EdgeS001G031082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ae407fdd6a45677d : q11EdgeS001G031082E0AtanP6 = N3.frac (315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanP6_exact : (q11EdgeS001G031082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G031082E0AtanP6 = N3.frac (315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ae407fdd6a45677d
  have hBridge2 : q11EdgeS001G031082E0AtanP5 = N3.frac (382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07af9134fc613799
  have hBridge3 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28724391059 : Int) * (28724391059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (825090641710359141481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E0AtanDown ^ 2) = (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanDown) := pow_two q11EdgeS001G031082E0AtanDown
  have hBridge10 : (q11EdgeS001G031082E0AtanDown ^ 2) = N3.frac (825090641710359141481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382391567443020489472725131755813934591771301449732598711188570112635163464906034473265344587958517131401 : Int) * (825090641710359141481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E0AtanP5 * (q11EdgeS001G031082E0AtanDown ^ 2)) = N3.frac (315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E0AtanP5 * (q11EdgeS001G031082E0AtanDown ^ 2)) = q11EdgeS001G031082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E0AtanDown ^ 2) 5 q11EdgeS001G031082E0AtanP5 q11EdgeS001G031082E0AtanP6 q11EdgeS001G031082E0AtanP5_exact hBridge19
def q11EdgeS001G031082E0AtanSeries : QI := ⟨((10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Rat) / (495 * 2 ^ 507)), ((10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS001G031082E0AtanShifted : QI := ⟨((10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Rat) / (495 * 2 ^ 507)), ((10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS001G031082E0AtanPositive : QI := ⟨((6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931 : Rat) / (9441375732421875 * 2 ^ 507)), ((6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317 : Rat) / (9441375732421875 * 2 ^ 507))⟩
def q11EdgeS001G031082E0AtanValue : QI := ⟨((417428059227 : Rat) / 274877906944), ((834856118455 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_33bbfa173f64227b : q11EdgeS001G031082E0AtanSeries.lo = N3.frac (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2533c24c073236c : q11EdgeS001G031082E0AtanSeries.hi = N3.frac (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanSeries_exact : atser q11EdgeS001G031082E0AtanRatio = q11EdgeS001G031082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082E0AtanRatio q11EdgeS001G031082E0AtanDown q11EdgeS001G031082E0AtanUp q11EdgeS001G031082E0AtanH0 q11EdgeS001G031082E0AtanP6 q11EdgeS001G031082E0AtanSeries
    q11EdgeS001G031082E0AtanDown_exact q11EdgeS001G031082E0AtanUp_exact q11EdgeS001G031082E0AtanH0_exact q11EdgeS001G031082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E0AtanDown = N3.frac (28724391059) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082E0AtanUp = N3.frac (57448782119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082E0AtanH0 = N3.frac (1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bcd83396b663782
  have hBridge7 : q11EdgeS001G031082E0AtanP6 = N3.frac (315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ae407fdd6a45677d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28724391059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28724391059 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (28724391059 : Int) * (1247121502437842919835763785884342999773176901766021181763414579172417466398463123090565251254699001623245282871204093931 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (35822805734112221869776867039692212470773881625113220143449639591290435891231447064243848950396564533962973289869540724275812562929 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanH0) = N3.frac (35822805734112221869776867039692212470773881625113220143449639591290435891231447064243848950396564533962973289869540724275812562929) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28724391059 : Int) * (315507703766191852193582476264551397728609253145551449054136450683606588956710591177817348449929534009568974237944845226744881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9062766665107221865627990018392559887561616539558745668835131070982183541701625843278700922950243415884499464044224250766249487470418979 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanP6) = N3.frac (9062766665107221865627990018392559887561616539558745668835131070982183541701625843278700922950243415884499464044224250766249487470418979) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9062766665107221865627990018392559887561616539558745668835131070982183541701625843278700922950243415884499464044224250766249487470418979 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (697135897315940143509845386030196914427816656889134282218087005460167964746278911021438532534634108914192266464940326982019191343878383 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanP6) / (13 : Rat)) = N3.frac (697135897315940143509845386030196914427816656889134282218087005460167964746278911021438532534634108914192266464940326982019191343878383) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((35822805734112221869776867039692212470773881625113220143449639591290435891231447064243848950396564533962973289869540724275812562929 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (697135897315940143509845386030196914427816656889134282218087005460167964746278911021438532534634108914192266464940326982019191343878383 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanH0) - ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanP6) / (13 : Rat))) = N3.frac (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((35822805734112221869776867039692212470773881625113220143449639591290435891231447064243848950396564533962973289869540724275812562929 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (697135897315940143509845386030196914427816656889134282218087005460167964746278911021438532534634108914192266464940326982019191343878383 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (10826778695751814241543962807998405340667897842751219758625616613096515277274868441443840978387470288364576731762199037355523123544798750621767340991036961 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanH0) + ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanP6) / (13 : Rat))) = N3.frac (10826778695751814241543962807998405340667897842751219758625616613096515277274868441443840978387470288364576731762199037355523123544798750621767340991036961) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57448782119 : Int) * 549755813888 - (28724391059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G031082E0AtanUp - q11EdgeS001G031082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((10826778695751814241543962807998405340667897842751219758625616613096515277274868441443840978387470288364576731762199037355523123544798750621767340991036961 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 507 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Int) * ((495 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanH0) + ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G031082E0AtanUp - q11EdgeS001G031082E0AtanDown)) = N3.frac (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082E0AtanSeries.lo = N3.frac (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33bbfa173f64227b
  have hBridge52 : q11EdgeS001G031082E0AtanSeries.hi = N3.frac (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2533c24c073236c
  have hInt53 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanH0) - ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanP6) / (13 : Rat))) = q11EdgeS001G031082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanH0) + ((q11EdgeS001G031082E0AtanDown * q11EdgeS001G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G031082E0AtanUp - q11EdgeS001G031082E0AtanDown)) = q11EdgeS001G031082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6efdbc11f5588376 : q11EdgeS001G031082E0AtanShifted.lo = N3.frac (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00130b23892b0a21 : q11EdgeS001G031082E0AtanShifted.hi = N3.frac (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanShifted_exact : atanS q11EdgeS001G031082E0AtanReduced = q11EdgeS001G031082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082E0AtanReduced q11EdgeS001G031082E0AtanRatio q11EdgeS001G031082E0AtanIndex q11EdgeS001G031082E0AtanSeries q11EdgeS001G031082E0AtanShifted
    q11EdgeS001G031082E0AtanIndex_exact q11EdgeS001G031082E0AtanRatio_exact q11EdgeS001G031082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E0AtanSeries.lo = N3.frac (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33bbfa173f64227b
  have hBridge5 : q11EdgeS001G031082E0AtanSeries.hi = N3.frac (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2533c24c073236c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Int) * 1) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Int) * 1 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082E0AtanSeries.lo) = N3.frac (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Int) * 1) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Int) * 1 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082E0AtanSeries.hi) = N3.frac (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082E0AtanShifted.lo = N3.frac (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6efdbc11f5588376
  have hBridge17 : q11EdgeS001G031082E0AtanShifted.hi = N3.frac (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00130b23892b0a21
  have hInt18 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082E0AtanSeries.lo) = q11EdgeS001G031082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082E0AtanSeries.hi) = q11EdgeS001G031082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bb87496568c28898 : q11EdgeS001G031082E0AtanPositive.lo = N3.frac (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4a7f48524026550 : q11EdgeS001G031082E0AtanPositive.hi = N3.frac (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E0AtanPositive_exact : atanP q11EdgeS001G031082E0AtanMagnitude = q11EdgeS001G031082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082E0AtanMagnitude q11EdgeS001G031082E0AtanReduced q11EdgeS001G031082E0AtanShifted q11EdgeS001G031082E0AtanPositive
    q11EdgeS001G031082E0AtanReduced_exact q11EdgeS001G031082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E0AtanMagnitude = N3.frac (481189476109031650409) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (1 : Int) * 25141843590000000000 < (481189476109031650409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456047632519031650408 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082E0AtanShifted.lo = N3.frac (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6efdbc11f5588376
  have hBridge24 : q11EdgeS001G031082E0AtanShifted.hi = N3.frac (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00130b23892b0a21
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 507 : Nat) : Int) - (10826778695940445287980292904987405661559940972798284709873072755635001934381137851931607577747767104894902479531255962514836634083525160285005585769676321 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) = (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931 : Int) * 100000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082E0AtanShifted.hi) = N3.frac (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 507 : Nat) : Int) - (10826778695751813551379424465217663265920965672856274475087126292853575881368733035877555879571348377140429522474431212305179323253875038422767910551437791 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) = (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317 : Int) * 200000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082E0AtanShifted.lo) = N3.frac (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082E0AtanPositive.lo = N3.frac (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb87496568c28898
  have hBridge46 : q11EdgeS001G031082E0AtanPositive.hi = N3.frac (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4a7f48524026550
  have hInt47 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) = (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082E0AtanShifted.hi) = q11EdgeS001G031082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) = (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082E0AtanShifted.lo) = q11EdgeS001G031082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082E0AtanValue_exact : atanI q11EdgeS001G031082E0AtanArgument = q11EdgeS001G031082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082E0AtanArgument q11EdgeS001G031082E0AtanMagnitude q11EdgeS001G031082E0AtanPositive q11EdgeS001G031082E0AtanValue
    q11EdgeS001G031082E0AtanMagnitude_exact q11EdgeS001G031082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E0AtanArgument = N3.frac (481189476109031650409) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (0 : Int) * 25141843590000000000 ≤ (481189476109031650409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481189476109031650409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082E0AtanPositive.lo = N3.frac (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb87496568c28898
  have hBridge10 : q11EdgeS001G031082E0AtanPositive.hi = N3.frac (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4a7f48524026550
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1669712236908 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) ≤ (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1893123851367727121454828990843966534469556409439762911646043045405624621225139781447860962426984084522577904252496884426843892625577393110585762099099623540673222803456 rfl
  have hInt13 : (6007376985465847382002441320170697245685392814323555681312039502610880418154482699135002581309393789135756903772020375232118724380085765405834600391510886578541157744931 : Int) * 1099511627776 < ((1669712236908 : Int)+1) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2062755911592698234151931018749933808175067156945288530722680653831646446207267212368590931375072941331154782864549588106267782155216722029545148928100376459326777196543 rfl
  have hBridge14 : (rdn q11EdgeS001G031082E0AtanPositive.lo) = N3.frac (1669712236908) 1099511627776 := root129_rdn_cert (1669712236908 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1669712236910 : Int)-1) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) < (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1893138346914825255141788603303411205554653034382454463281242982400721640466399861975912319226680708660674632820357613592167699742740386546350875335734145166925723860991 rfl
  have hInt17 : (6007376985469445246871327859331449354069699794378353686343781191586555409348649102361223797222735685702939309669269047473235404761121782868716789228409213881841909956317 : Int) * 1099511627776 ≤ (1669712236910 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2062741416045600100464971406290489137089970532002596979087480716836549426966007131840539574575376317193058054296688858940943975038053728593780035691465854833074276139008 rfl
  have hBridge18 : (rup q11EdgeS001G031082E0AtanPositive.hi) = N3.frac (1669712236910) 1099511627776 := root129_rup_cert (1669712236910 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082E0AtanValue.lo = N3.frac (417428059227) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G031082E0AtanValue.hi = N3.frac (834856118455) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669712236908 : Int) * 274877906944 = (417428059227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082E0AtanPositive.lo) = q11EdgeS001G031082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669712236910 : Int) * 549755813888 = (834856118455 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082E0AtanPositive.hi) = q11EdgeS001G031082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082E0 : EV := ⟨⟨((-58493263473 : Rat) / 549755813888), ((-58493263327 : Rat) / 549755813888)⟩, ⟨((1926999618151 : Rat) / 2199023255552), ((1926999618393 : Rat) / 2199023255552)⟩, ⟨((417428059227 : Rat) / 274877906944), ((834856118455 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G031082E0AtU_exact : edge q11EdgeS001G031082E0U q11EdgeS001G031082Y = q11EdgeS001G031082E0 := by
  refine q11Edge082_exact q11EdgeS001G031082E0U q11EdgeS001G031082Y q11EdgeS001G031082E0LogArgument q11EdgeS001G031082E0AtanArgument q11EdgeS001G031082E0LogValue q11EdgeS001G031082E0AtanValue q11EdgeS001G031082E0
    q11EdgeS001G031082E0LogArgument_exact q11EdgeS001G031082E0AtanArgument_exact q11EdgeS001G031082E0LogValue_exact q11EdgeS001G031082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E0U = N3.frac (481189476109031650409) (200602689021094205000) := rfl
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
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (481189476109031650409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481189476109031650409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082E0LogValue.lo = N3.frac (1926999618151) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G031082E0LogValue.hi = N3.frac (1926999618393) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1926999618151 : Int) * (2199023255552 : Int) = (1926999618151 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.lo) = N3.frac (1926999618151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1926999618393 : Int) * (2199023255552 : Int) = (1926999618393 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.hi) = N3.frac (1926999618393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082E0AtanValue.lo = N3.frac (417428059227) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G031082E0AtanValue.hi = N3.frac (834856118455) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1926999618151 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-272023637401 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.lo) - (1 : Rat)) = N3.frac (-272023637401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481189476109031650409 : Int) * (-272023637401 : Int) * (441129978283652026680381276160000 : Int) = (-130894911570260378012090409347009 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.lo) - (1 : Rat))) = N3.frac (-130894911570260378012090409347009) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86158198883525786461011968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (417428059227 : Int) * (86158198883525786461011968 : Int) = (16398298398691391101453125 : Int) * 40120537804218841 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082E0AtanValue.lo) = N3.frac (16398298398691391101453125) (86158198883525786461011968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86158198883525786461011968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130894911570260378012090409347009 : Int) * 86158198883525786461011968 + (16398298398691391101453125 : Int) * 441129978283652026680381276160000) * (441129978283652026680381276160000 : Int) = (-46935623768960455572650409347009 : Int) * 441129978283652026680381276160000 * 86158198883525786461011968 := rfl
  have hBridge57 : ((q11EdgeS001G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E0AtanValue.lo)) = N3.frac (-46935623768960455572650409347009) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1926999618393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-272023637159 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.hi) - (1 : Rat)) = N3.frac (-272023637159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481189476109031650409 : Int) * (-272023637159 : Int) * (441129978283652026680381276160000 : Int) = (-130894911453812524793704749948031 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.hi) - (1 : Rat))) = N3.frac (-130894911453812524793704749948031) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (834856118455 : Int) * (172316397767051572922023936 : Int) = (32796596797422066333515625 : Int) * 40120537804218841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082E0AtanValue.hi) = N3.frac (32796596797422066333515625) (172316397767051572922023936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172316397767051572922023936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130894911453812524793704749948031 : Int) * 172316397767051572922023936 + (32796596797422066333515625 : Int) * 441129978283652026680381276160000) * (441129978283652026680381276160000 : Int) = (-46935623652412034979904749948031 : Int) * 441129978283652026680381276160000 * 172316397767051572922023936 := rfl
  have hBridge77 : ((q11EdgeS001G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E0AtanValue.hi)) = N3.frac (-46935623652412034979904749948031) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441129978283652026680381276160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-116986526946 : Int) * 441129978283652026680381276160000 ≤ (-46935623768960455572650409347009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277226000472553285323116580438016 rfl
  have hInt80 : (-46935623768960455572650409347009 : Int) * 1099511627776 < ((-116986526946 : Int)+1) * 441129978283652026680381276160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163903977811098741357264695721983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E0AtanValue.lo))) = N3.frac (-116986526946) 1099511627776 := root129_rdn_cert (-116986526946 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441129978283652026680381276160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-116986526654 : Int)-1) * 441129978283652026680381276160000 < (-46935623652412034979904749948031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54745960581472264260939828690943 rfl
  have hInt84 : (-46935623652412034979904749948031 : Int) * 1099511627776 ≤ (-116986526654 : Int) * 441129978283652026680381276160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386384017702179762419441447469056 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E0AtanValue.hi))) = N3.frac (-116986526654) 1099511627776 := root129_rup_cert (-116986526654 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082E0.g.lo = N3.frac (-58493263473) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-116986526946 : Int) * 549755813888 = (-58493263473 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E0AtanValue.lo))) = q11EdgeS001G031082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082E0.g.hi = N3.frac (-58493263327) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-116986526654 : Int) * 549755813888 = (-58493263327 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E0AtanValue.hi))) = q11EdgeS001G031082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082E0.l.lo = N3.frac (1926999618151) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1926999618151 : Int) * 2199023255552 = (1926999618151 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.lo) = q11EdgeS001G031082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082E0.l.hi = N3.frac (1926999618393) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1926999618393 : Int) * 2199023255552 = (1926999618393 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E0LogValue.hi) = q11EdgeS001G031082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082E0.a.lo = N3.frac (417428059227) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417428059227 : Int) * 274877906944 = (417428059227 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G031082E0AtanValue.lo = q11EdgeS001G031082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082E0.a.hi = N3.frac (834856118455) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834856118455 : Int) * 549755813888 = (834856118455 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G031082E0AtanValue.hi = q11EdgeS001G031082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082E0_exact : edge (q11EdgeS001G031082X) q11EdgeS001G031082Y = q11EdgeS001G031082E0 := by
  rw [q11EdgeS001G031082E0U_exact]
  exact q11EdgeS001G031082E0AtU_exact

end Li2Lean.P0.Q11Data
end
