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
def q11EdgeS001G031082P00U : Rat := ((431038803853758099159 : Rat) / 200602689021094205000)
def q11EdgeS001G031082P00LogArgument : Rat := ((186426562726782572043104225233588876507281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082P00AtanArgument : Rat := ((143679601284586033053 : Rat) / 8380614530000000000)
theorem q11EdgeS001G031082P00U_exact : q11EdgeS001G031082X - pinnedEdge 0 = q11EdgeS001G031082P00U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (8 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (431038803853758099159 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 0) = N3.frac (431038803853758099159) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P00U = N3.frac (431038803853758099159) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (431038803853758099159 : Int) * 200602689021094205000 = (431038803853758099159 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 0) = q11EdgeS001G031082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P00LogArgument_exact : q11EdgeS001G031082P00U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P00LogArgument := by
  have hBridge1 : q11EdgeS001G031082P00U = N3.frac (431038803853758099159) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (431038803853758099159 : Int) * (431038803853758099159 : Int) * (40241438842493829491079455484582025000000 : Int) = (185794450427678547955004225233588876507281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082P00U * q11EdgeS001G031082P00U) = N3.frac (185794450427678547955004225233588876507281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00U ^ 2) = (q11EdgeS001G031082P00U * q11EdgeS001G031082P00U) := pow_two q11EdgeS001G031082P00U
  have hBridge8 : (q11EdgeS001G031082P00U ^ 2) = N3.frac (185794450427678547955004225233588876507281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((185794450427678547955004225233588876507281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (186426562726782572043104225233588876507281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P00U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (186426562726782572043104225233588876507281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P00LogArgument = N3.frac (186426562726782572043104225233588876507281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186426562726782572043104225233588876507281 : Int) * 40241438842493829491079455484582025000000 = (186426562726782572043104225233588876507281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082P00U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P00AtanArgument_exact : q11EdgeS001G031082P00U / q11EdgeS001G031082Y = q11EdgeS001G031082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P00U = N3.frac (431038803853758099159) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (431038803853758099159 : Int) * 40120537804218841 * (8380614530000000000 : Int) = (143679601284586033053 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P00U / q11EdgeS001G031082Y) = N3.frac (143679601284586033053) (8380614530000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P00AtanArgument = N3.frac (143679601284586033053) (8380614530000000000) := rfl
  have hInt10 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (143679601284586033053 : Int) * 8380614530000000000 = (143679601284586033053 : Int) * 8380614530000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P00U / q11EdgeS001G031082Y) = q11EdgeS001G031082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P00LogK : Int := 2
def q11EdgeS001G031082P00LogDown : Rat := ((318356803553 : Rat) / 274877906944)
def q11EdgeS001G031082P00LogUp : Rat := ((1273427214213 : Rat) / 1099511627776)
def q11EdgeS001G031082P00LogY : Rat := ((43478896609 : Rat) / 593234710497)
theorem q11EdgeS001G031082P00LogK_exact : logRed q11EdgeS001G031082P00LogArgument = q11EdgeS001G031082P00LogK := by
  have hBridge1 : q11EdgeS001G031082P00LogArgument = N3.frac (186426562726782572043104225233588876507281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1553551366914738492416190758851512100879 : Int) * 186426562726782572043104225233588876507281 + (7197139309233030999067898564178941165122 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P00LogArgument.num = (186426562726782572043104225233588876507281 : Int) ∧ q11EdgeS001G031082P00LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (-1553551366914738492416190758851512100879) (7197139309233030999067898564178941165122) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186426562726782572043104225233588876507281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186426562726782572043104225233588876507281 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186426562726782572043104225233588876507281 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (186426562726782572043104225233588876507281 : Int) * 1 * (321931510739950635928635643876656200000000 : Int) = (186426562726782572043104225233588876507281 : Int) * 40241438842493829491079455484582025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P00LogArgument / pow2z (3 : Int)) = N3.frac (186426562726782572043104225233588876507281) (321931510739950635928635643876656200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (186426562726782572043104225233588876507281 : Int) * 3 ≤ (4 : Int) * 321931510739950635928635643876656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 728446354779454827585229899805858170478157 rfl
  have hBridge42 : (q11EdgeS001G031082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (321931510739950635928635643876656200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321931510739950635928635643876656199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186426562726782572043104225233588876507281 : Int) * 3 < (2 : Int) * 321931510739950635928635643876656200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84583333299553555727958612052545770478156 rfl
  have hBridge46 : (q11EdgeS001G031082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186426562726782572043104225233588876507281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G031082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS001G031082P00LogDown_exact : rdn (q11EdgeS001G031082P00LogArgument / pow2z q11EdgeS001G031082P00LogK) = q11EdgeS001G031082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogArgument = N3.frac (186426562726782572043104225233588876507281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160965755369975317964317821938328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186426562726782572043104225233588876507281 : Int) * 1 * (160965755369975317964317821938328100000000 : Int) = (186426562726782572043104225233588876507281 : Int) * 40241438842493829491079455484582025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P00LogArgument / pow2z q11EdgeS001G031082P00LogK) = N3.frac (186426562726782572043104225233588876507281) (160965755369975317964317821938328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160965755369975317964317821938328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273427214212 : Int) * 160965755369975317964317821938328100000000 ≤ (186426562726782572043104225233588876507281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91326395841353912698028987048620625837056 rfl
  have hInt18 : (186426562726782572043104225233588876507281 : Int) * 1099511627776 < ((1273427214212 : Int)+1) * 160965755369975317964317821938328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69639359528621405266288834889707474162943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P00LogArgument / pow2z q11EdgeS001G031082P00LogK)) = N3.frac (1273427214212) 1099511627776 := root129_rdn_cert (1273427214212 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P00LogDown = N3.frac (318356803553) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273427214212 : Int) * 274877906944 = (318356803553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P00LogArgument / pow2z q11EdgeS001G031082P00LogK)) = q11EdgeS001G031082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P00LogUp_exact : rup (q11EdgeS001G031082P00LogArgument / pow2z q11EdgeS001G031082P00LogK) = q11EdgeS001G031082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogArgument = N3.frac (186426562726782572043104225233588876507281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160965755369975317964317821938328100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186426562726782572043104225233588876507281 : Int) * 1 * (160965755369975317964317821938328100000000 : Int) = (186426562726782572043104225233588876507281 : Int) * 40241438842493829491079455484582025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P00LogArgument / pow2z q11EdgeS001G031082P00LogK) = N3.frac (186426562726782572043104225233588876507281) (160965755369975317964317821938328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160965755369975317964317821938328100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273427214213 : Int)-1) * 160965755369975317964317821938328100000000 < (186426562726782572043104225233588876507281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91326395841353912698028987048620625837055 rfl
  have hInt18 : (186426562726782572043104225233588876507281 : Int) * 1099511627776 ≤ (1273427214213 : Int) * 160965755369975317964317821938328100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69639359528621405266288834889707474162944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P00LogArgument / pow2z q11EdgeS001G031082P00LogK)) = N3.frac (1273427214213) 1099511627776 := root129_rup_cert (1273427214213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P00LogUp = N3.frac (1273427214213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273427214213 : Int) * 1099511627776 = (1273427214213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P00LogArgument / pow2z q11EdgeS001G031082P00LogK)) = q11EdgeS001G031082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P00LogY_exact : logCoordinate q11EdgeS001G031082P00LogDown = q11EdgeS001G031082P00LogY := by
  have hBridge1 : q11EdgeS001G031082P00LogDown = N3.frac (318356803553) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318356803553 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43478896609 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P00LogDown - (1 : Rat)) = N3.frac (43478896609) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318356803553 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (593234710497 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P00LogDown + (1 : Rat)) = N3.frac (593234710497) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43478896609 : Int) * 274877906944 * (593234710497 : Int) = (43478896609 : Int) * 274877906944 * (593234710497 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P00LogDown - (1 : Rat)) / (q11EdgeS001G031082P00LogDown + (1 : Rat))) = N3.frac (43478896609) (593234710497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P00LogDown = ((q11EdgeS001G031082P00LogDown - (1 : Rat)) / (q11EdgeS001G031082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P00LogDown = N3.frac (43478896609) (593234710497) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt23 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43478896609 : Int) * 593234710497 = (43478896609 : Int) * 593234710497 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P00LogDown = q11EdgeS001G031082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P00LogH0 : Rat := ((2082119751005613534102089247293026501008388437250558788997096557059257109182743545689128099274981878228325607765781787148 : Rat) / 2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865)
def q11EdgeS001G031082P00LogH1 : Rat := ((1974943817931027353856038499424987174827333661111715828562319113128832453503172838494389193954443 : Rat) / 5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985)
def q11EdgeS001G031082P00LogH2 : Rat := ((3369148492107719299589195435637563562764050297540733559607720725872909408 : Rat) / 16781085610309706318264276092451768471466798234400690170325116724649065665)
def q11EdgeS001G031082P00LogH3 : Rat := ((1368098941846203687073391491246467133746713596855 : Rat) / 9536674083203918978581330548055349289940166988237)
def q11EdgeS001G031082P00LogH4 : Rat := ((432023929908453158571892 : Rat) / 3871201639123053421857099)
def q11EdgeS001G031082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P00LogP1 : Rat := ((1890414450336111698881 : Rat) / 351927421738459401987009)
def q11EdgeS001G031082P00LogP2 : Rat := ((3573666794039583324870353535024672016652161 : Rat) / 123852910171479467254302994130588951817404766081)
def q11EdgeS001G031082P00LogP3 : Rat := ((6755711348138753406693221775302754152518112225893228155749931841 : Rat) / 43587235351453782644842275564809788237576099310131662780065238245841729)
def q11EdgeS001G031082P00LogP4 : Rat := ((12771094354821153663372160405924164662002054784871362747144511091883954509678465969921 : Rat) / 15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561)
def q11EdgeS001G031082P00LogP5 : Rat := ((24142661314959850271077654329789280098622463856408761308849628716271062182946101164524474312662092755358401 : Rat) / 5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049)
def q11EdgeS001G031082P00LogP6 : Rat := ((45639635819370733032361367512056019328995271149447807039457818605464035915081803050187300107373851661702136944986764476145649281 : Rat) / 1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441)
theorem q11EdgeS001G031082P00LogH6_exact : hsum (q11EdgeS001G031082P00LogY ^ 2) 6 0 = q11EdgeS001G031082P00LogH6 := by
  have hBridge1 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt2 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge6 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge8 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P00LogH5_exact : hsum (q11EdgeS001G031082P00LogY ^ 2) 5 1 = q11EdgeS001G031082P00LogH5 := by
  have hBridge1 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt2 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge6 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge8 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1890414450336111698881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 351927421738459401987009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH6)) = q11EdgeS001G031082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 5 0 q11EdgeS001G031082P00LogH6 q11EdgeS001G031082P00LogH5 q11EdgeS001G031082P00LogH6_exact hBridge32
theorem q11EdgeS001G031082P00LogH4_exact : hsum (q11EdgeS001G031082P00LogY ^ 2) 4 2 = q11EdgeS001G031082P00LogH4 := by
  have hBridge1 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt2 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge6 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge8 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogH4 = N3.frac (432023929908453158571892) (3871201639123053421857099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3871201639123053421857099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1890414450336111698881 : Int) * (1 : Int) * (3871201639123053421857099 : Int) = (1890414450336111698881 : Int) * 351927421738459401987009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH5) = N3.frac (1890414450336111698881) (3871201639123053421857099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3871201639123053421857099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3871201639123053421857099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3871201639123053421857099 + (1890414450336111698881 : Int) * 9) * (3871201639123053421857099 : Int) = (432023929908453158571892 : Int) * 9 * 3871201639123053421857099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH5)) = N3.frac (432023929908453158571892) (3871201639123053421857099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3871201639123053421857099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3871201639123053421857099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (432023929908453158571892 : Int) * 3871201639123053421857099 = (432023929908453158571892 : Int) * 3871201639123053421857099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH5)) = q11EdgeS001G031082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 4 1 q11EdgeS001G031082P00LogH5 q11EdgeS001G031082P00LogH4 q11EdgeS001G031082P00LogH5_exact hBridge32
theorem q11EdgeS001G031082P00LogH3_exact : hsum (q11EdgeS001G031082P00LogY ^ 2) 3 3 = q11EdgeS001G031082P00LogH3 := by
  have hBridge1 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt2 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge6 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge8 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogH3 = N3.frac (1368098941846203687073391491246467133746713596855) (9536674083203918978581330548055349289940166988237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P00LogH4 = N3.frac (432023929908453158571892) (3871201639123053421857099) := rfl
  have hInt19 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3871201639123053421857099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1362382011886274139797332935436478469991452426891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1890414450336111698881 : Int) * (432023929908453158571892 : Int) * (1362382011886274139797332935436478469991452426891 : Int) = (816704279989935325151222258569809107894452852 : Int) * 351927421738459401987009 * 3871201639123053421857099 := rfl
  have hBridge23 : ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH4) = N3.frac (816704279989935325151222258569809107894452852) (1362382011886274139797332935436478469991452426891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1362382011886274139797332935436478469991452426891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9536674083203918978581330548055349289940166988237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1362382011886274139797332935436478469991452426891 + (816704279989935325151222258569809107894452852 : Int) * 7) * (9536674083203918978581330548055349289940166988237 : Int) = (1368098941846203687073391491246467133746713596855 : Int) * 7 * 1362382011886274139797332935436478469991452426891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH4)) = N3.frac (1368098941846203687073391491246467133746713596855) (9536674083203918978581330548055349289940166988237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9536674083203918978581330548055349289940166988237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9536674083203918978581330548055349289940166988237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1368098941846203687073391491246467133746713596855 : Int) * 9536674083203918978581330548055349289940166988237 = (1368098941846203687073391491246467133746713596855 : Int) * 9536674083203918978581330548055349289940166988237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH4)) = q11EdgeS001G031082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 3 2 q11EdgeS001G031082P00LogH4 q11EdgeS001G031082P00LogH3 q11EdgeS001G031082P00LogH4_exact hBridge32
theorem q11EdgeS001G031082P00LogH2_exact : hsum (q11EdgeS001G031082P00LogY ^ 2) 2 4 = q11EdgeS001G031082P00LogH2 := by
  have hBridge1 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt2 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge6 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge8 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogH2 = N3.frac (3369148492107719299589195435637563562764050297540733559607720725872909408) (16781085610309706318264276092451768471466798234400690170325116724649065665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P00LogH3 = N3.frac (1368098941846203687073391491246467133746713596855) (9536674083203918978581330548055349289940166988237) := rfl
  have hInt19 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9536674083203918978581330548055349289940166988237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3356217122061941263652855218490353694293359646880138034065023344929813133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1890414450336111698881 : Int) * (1368098941846203687073391491246467133746713596855 : Int) * (3356217122061941263652855218490353694293359646880138034065023344929813133 : Int) = (2586274009155607187268043429441973694138130132119105108539476188619255 : Int) * 351927421738459401987009 * 9536674083203918978581330548055349289940166988237 := rfl
  have hBridge23 : ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH3) = N3.frac (2586274009155607187268043429441973694138130132119105108539476188619255) (3356217122061941263652855218490353694293359646880138034065023344929813133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3356217122061941263652855218490353694293359646880138034065023344929813133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16781085610309706318264276092451768471466798234400690170325116724649065665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3356217122061941263652855218490353694293359646880138034065023344929813133 + (2586274009155607187268043429441973694138130132119105108539476188619255 : Int) * 5) * (16781085610309706318264276092451768471466798234400690170325116724649065665 : Int) = (3369148492107719299589195435637563562764050297540733559607720725872909408 : Int) * 5 * 3356217122061941263652855218490353694293359646880138034065023344929813133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH3)) = N3.frac (3369148492107719299589195435637563562764050297540733559607720725872909408) (16781085610309706318264276092451768471466798234400690170325116724649065665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16781085610309706318264276092451768471466798234400690170325116724649065665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16781085610309706318264276092451768471466798234400690170325116724649065665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3369148492107719299589195435637563562764050297540733559607720725872909408 : Int) * 16781085610309706318264276092451768471466798234400690170325116724649065665 = (3369148492107719299589195435637563562764050297540733559607720725872909408 : Int) * 16781085610309706318264276092451768471466798234400690170325116724649065665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH3)) = q11EdgeS001G031082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 2 3 q11EdgeS001G031082P00LogH3 q11EdgeS001G031082P00LogH2 q11EdgeS001G031082P00LogH3_exact hBridge32
theorem q11EdgeS001G031082P00LogH1_exact : hsum (q11EdgeS001G031082P00LogY ^ 2) 1 5 = q11EdgeS001G031082P00LogH1 := by
  have hBridge1 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt2 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge6 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge8 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogH1 = N3.frac (1974943817931027353856038499424987174827333661111715828562319113128832453503172838494389193954443) (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P00LogH2 = N3.frac (3369148492107719299589195435637563562764050297540733559607720725872909408) (16781085610309706318264276092451768471466798234400690170325116724649065665) := rfl
  have hInt19 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16781085610309706318264276092451768471466798234400690170325116724649065665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1890414450336111698881 : Int) * (3369148492107719299589195435637563562764050297540733559607720725872909408 : Int) * (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 : Int) = (6369086994808553743951979069642491005106715003458050202341321084773358301521483672817087972448 : Int) * 351927421738459401987009 * 16781085610309706318264276092451768471466798234400690170325116724649065665 := rfl
  have hBridge23 : ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH2) = N3.frac (6369086994808553743951979069642491005106715003458050202341321084773358301521483672817087972448) (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 + (6369086994808553743951979069642491005106715003458050202341321084773358301521483672817087972448 : Int) * 3) * (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 : Int) = (1974943817931027353856038499424987174827333661111715828562319113128832453503172838494389193954443 : Int) * 3 * 5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH2)) = N3.frac (1974943817931027353856038499424987174827333661111715828562319113128832453503172838494389193954443) (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1974943817931027353856038499424987174827333661111715828562319113128832453503172838494389193954443 : Int) * 5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 = (1974943817931027353856038499424987174827333661111715828562319113128832453503172838494389193954443 : Int) * 5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH2)) = q11EdgeS001G031082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 1 4 q11EdgeS001G031082P00LogH2 q11EdgeS001G031082P00LogH1 q11EdgeS001G031082P00LogH2_exact hBridge32
theorem q11EdgeS001G031082P00LogH0_exact : hsum (q11EdgeS001G031082P00LogY ^ 2) 0 6 = q11EdgeS001G031082P00LogH0 := by
  have hBridge1 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt2 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge6 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge8 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P00LogH0 = N3.frac (2082119751005613534102089247293026501008388437250558788997096557059257109182743545689128099274981878228325607765781787148) (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P00LogH1 = N3.frac (1974943817931027353856038499424987174827333661111715828562319113128832453503172838494389193954443) (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985) := rfl
  have hInt19 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1890414450336111698881 : Int) * (1974943817931027353856038499424987174827333661111715828562319113128832453503172838494389193954443 : Int) * (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 : Int) = (3733462332018784934914044353455547492700542188889842341279627107240909202626340162108268438845455875067786051248078283 : Int) * 351927421738459401987009 * 5905724192808656400336259561066034051466680838324773335079933376132177285604954064464716317945985 := rfl
  have hBridge23 : ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH1) = N3.frac (3733462332018784934914044353455547492700542188889842341279627107240909202626340162108268438845455875067786051248078283) (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 + (3733462332018784934914044353455547492700542188889842341279627107240909202626340162108268438845455875067786051248078283 : Int) * 1) * (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 : Int) = (2082119751005613534102089247293026501008388437250558788997096557059257109182743545689128099274981878228325607765781787148 : Int) * 1 * 2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH1)) = N3.frac (2082119751005613534102089247293026501008388437250558788997096557059257109182743545689128099274981878228325607765781787148) (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2082119751005613534102089247293026501008388437250558788997096557059257109182743545689128099274981878228325607765781787148 : Int) * 2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 = (2082119751005613534102089247293026501008388437250558788997096557059257109182743545689128099274981878228325607765781787148 : Int) * 2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P00LogY ^ 2) * q11EdgeS001G031082P00LogH1)) = q11EdgeS001G031082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 0 5 q11EdgeS001G031082P00LogH1 q11EdgeS001G031082P00LogH0 q11EdgeS001G031082P00LogH1_exact hBridge32
theorem q11EdgeS001G031082P00LogP0_exact : (q11EdgeS001G031082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P00LogP0 := by
  have hBridge1 : q11EdgeS001G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P00LogP1_exact : (q11EdgeS001G031082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P00LogP1 := by
  have hBridge1 : q11EdgeS001G031082P00LogP1 = N3.frac (1890414450336111698881) (351927421738459401987009) := rfl
  have hBridge2 : q11EdgeS001G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt4 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge8 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge10 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1890414450336111698881 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 1 * 351927421738459401987009 := rfl
  have hBridge15 : (q11EdgeS001G031082P00LogP0 * (q11EdgeS001G031082P00LogY ^ 2)) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1890414450336111698881 : Int) * 351927421738459401987009 = (1890414450336111698881 : Int) * 351927421738459401987009 := rfl
  have hBridge19 : (q11EdgeS001G031082P00LogP0 * (q11EdgeS001G031082P00LogY ^ 2)) = q11EdgeS001G031082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 0 q11EdgeS001G031082P00LogP0 q11EdgeS001G031082P00LogP1 q11EdgeS001G031082P00LogP0_exact hBridge19
theorem q11EdgeS001G031082P00LogP2_exact : (q11EdgeS001G031082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P00LogP2 := by
  have hBridge1 : q11EdgeS001G031082P00LogP2 = N3.frac (3573666794039583324870353535024672016652161) (123852910171479467254302994130588951817404766081) := rfl
  have hBridge2 : q11EdgeS001G031082P00LogP1 = N3.frac (1890414450336111698881) (351927421738459401987009) := rfl
  have hBridge3 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt4 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge8 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge10 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge9.trans hBridge8
  have hInt11 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123852910171479467254302994130588951817404766081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1890414450336111698881 : Int) * (1890414450336111698881 : Int) * (123852910171479467254302994130588951817404766081 : Int) = (3573666794039583324870353535024672016652161 : Int) * 351927421738459401987009 * 351927421738459401987009 := rfl
  have hBridge15 : (q11EdgeS001G031082P00LogP1 * (q11EdgeS001G031082P00LogY ^ 2)) = N3.frac (3573666794039583324870353535024672016652161) (123852910171479467254302994130588951817404766081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123852910171479467254302994130588951817404766081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123852910171479467254302994130588951817404766081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3573666794039583324870353535024672016652161 : Int) * 123852910171479467254302994130588951817404766081 = (3573666794039583324870353535024672016652161 : Int) * 123852910171479467254302994130588951817404766081 := rfl
  have hBridge19 : (q11EdgeS001G031082P00LogP1 * (q11EdgeS001G031082P00LogY ^ 2)) = q11EdgeS001G031082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 1 q11EdgeS001G031082P00LogP1 q11EdgeS001G031082P00LogP2 q11EdgeS001G031082P00LogP1_exact hBridge19
theorem q11EdgeS001G031082P00LogP3_exact : (q11EdgeS001G031082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P00LogP3 := by
  have hBridge1 : q11EdgeS001G031082P00LogP3 = N3.frac (6755711348138753406693221775302754152518112225893228155749931841) (43587235351453782644842275564809788237576099310131662780065238245841729) := rfl
  have hBridge2 : q11EdgeS001G031082P00LogP2 = N3.frac (3573666794039583324870353535024672016652161) (123852910171479467254302994130588951817404766081) := rfl
  have hBridge3 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt4 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge8 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge10 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge9.trans hBridge8
  have hInt11 : (123852910171479467254302994130588951817404766081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43587235351453782644842275564809788237576099310131662780065238245841729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3573666794039583324870353535024672016652161 : Int) * (1890414450336111698881 : Int) * (43587235351453782644842275564809788237576099310131662780065238245841729 : Int) = (6755711348138753406693221775302754152518112225893228155749931841 : Int) * 123852910171479467254302994130588951817404766081 * 351927421738459401987009 := rfl
  have hBridge15 : (q11EdgeS001G031082P00LogP2 * (q11EdgeS001G031082P00LogY ^ 2)) = N3.frac (6755711348138753406693221775302754152518112225893228155749931841) (43587235351453782644842275564809788237576099310131662780065238245841729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43587235351453782644842275564809788237576099310131662780065238245841729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43587235351453782644842275564809788237576099310131662780065238245841729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6755711348138753406693221775302754152518112225893228155749931841 : Int) * 43587235351453782644842275564809788237576099310131662780065238245841729 = (6755711348138753406693221775302754152518112225893228155749931841 : Int) * 43587235351453782644842275564809788237576099310131662780065238245841729 := rfl
  have hBridge19 : (q11EdgeS001G031082P00LogP2 * (q11EdgeS001G031082P00LogY ^ 2)) = q11EdgeS001G031082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 2 q11EdgeS001G031082P00LogP2 q11EdgeS001G031082P00LogP3 q11EdgeS001G031082P00LogP2_exact hBridge19
theorem q11EdgeS001G031082P00LogP4_exact : (q11EdgeS001G031082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P00LogP4 := by
  have hBridge1 : q11EdgeS001G031082P00LogP4 = N3.frac (12771094354821153663372160405924164662002054784871362747144511091883954509678465969921) (15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561) := rfl
  have hBridge2 : q11EdgeS001G031082P00LogP3 = N3.frac (6755711348138753406693221775302754152518112225893228155749931841) (43587235351453782644842275564809788237576099310131662780065238245841729) := rfl
  have hBridge3 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt4 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge8 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge10 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge9.trans hBridge8
  have hInt11 : (43587235351453782644842275564809788237576099310131662780065238245841729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6755711348138753406693221775302754152518112225893228155749931841 : Int) * (1890414450336111698881 : Int) * (15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561 : Int) = (12771094354821153663372160405924164662002054784871362747144511091883954509678465969921 : Int) * 43587235351453782644842275564809788237576099310131662780065238245841729 * 351927421738459401987009 := rfl
  have hBridge15 : (q11EdgeS001G031082P00LogP3 * (q11EdgeS001G031082P00LogY ^ 2)) = N3.frac (12771094354821153663372160405924164662002054784871362747144511091883954509678465969921) (15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12771094354821153663372160405924164662002054784871362747144511091883954509678465969921 : Int) * 15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561 = (12771094354821153663372160405924164662002054784871362747144511091883954509678465969921 : Int) * 15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561 := rfl
  have hBridge19 : (q11EdgeS001G031082P00LogP3 * (q11EdgeS001G031082P00LogY ^ 2)) = q11EdgeS001G031082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 3 q11EdgeS001G031082P00LogP3 q11EdgeS001G031082P00LogP4 q11EdgeS001G031082P00LogP3_exact hBridge19
theorem q11EdgeS001G031082P00LogP5_exact : (q11EdgeS001G031082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P00LogP5 := by
  have hBridge1 : q11EdgeS001G031082P00LogP5 = N3.frac (24142661314959850271077654329789280098622463856408761308849628716271062182946101164524474312662092755358401) (5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049) := rfl
  have hBridge2 : q11EdgeS001G031082P00LogP4 = N3.frac (12771094354821153663372160405924164662002054784871362747144511091883954509678465969921) (15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561) := rfl
  have hBridge3 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt4 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge8 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge10 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge9.trans hBridge8
  have hInt11 : (15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12771094354821153663372160405924164662002054784871362747144511091883954509678465969921 : Int) * (1890414450336111698881 : Int) * (5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049 : Int) = (24142661314959850271077654329789280098622463856408761308849628716271062182946101164524474312662092755358401 : Int) * 15339543357944562078795479379392296237575794385259151519688138639304356585986893673934328098561 * 351927421738459401987009 := rfl
  have hBridge15 : (q11EdgeS001G031082P00LogP4 * (q11EdgeS001G031082P00LogY ^ 2)) = N3.frac (24142661314959850271077654329789280098622463856408761308849628716271062182946101164524474312662092755358401) (5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24142661314959850271077654329789280098622463856408761308849628716271062182946101164524474312662092755358401 : Int) * 5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049 = (24142661314959850271077654329789280098622463856408761308849628716271062182946101164524474312662092755358401 : Int) * 5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049 := rfl
  have hBridge19 : (q11EdgeS001G031082P00LogP4 * (q11EdgeS001G031082P00LogY ^ 2)) = q11EdgeS001G031082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 4 q11EdgeS001G031082P00LogP4 q11EdgeS001G031082P00LogP5 q11EdgeS001G031082P00LogP4_exact hBridge19
theorem q11EdgeS001G031082P00LogP6_exact : (q11EdgeS001G031082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P00LogP6 := by
  have hBridge1 : q11EdgeS001G031082P00LogP6 = N3.frac (45639635819370733032361367512056019328995271149447807039457818605464035915081803050187300107373851661702136944986764476145649281) (1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441) := rfl
  have hBridge2 : q11EdgeS001G031082P00LogP5 = N3.frac (24142661314959850271077654329789280098622463856408761308849628716271062182946101164524474312662092755358401) (5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049) := rfl
  have hBridge3 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hInt4 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge8 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge10 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge9.trans hBridge8
  have hInt11 : (5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24142661314959850271077654329789280098622463856408761308849628716271062182946101164524474312662092755358401 : Int) * (1890414450336111698881 : Int) * (1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441 : Int) = (45639635819370733032361367512056019328995271149447807039457818605464035915081803050187300107373851661702136944986764476145649281 : Int) * 5398405944606739608226429098544340139001786740419919341963160857018223896052252481888363196976977720398072264193594049 * 351927421738459401987009 := rfl
  have hBridge15 : (q11EdgeS001G031082P00LogP5 * (q11EdgeS001G031082P00LogY ^ 2)) = N3.frac (45639635819370733032361367512056019328995271149447807039457818605464035915081803050187300107373851661702136944986764476145649281) (1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45639635819370733032361367512056019328995271149447807039457818605464035915081803050187300107373851661702136944986764476145649281 : Int) * 1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441 = (45639635819370733032361367512056019328995271149447807039457818605464035915081803050187300107373851661702136944986764476145649281 : Int) * 1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441 := rfl
  have hBridge19 : (q11EdgeS001G031082P00LogP5 * (q11EdgeS001G031082P00LogY ^ 2)) = q11EdgeS001G031082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00LogY ^ 2) 5 q11EdgeS001G031082P00LogP5 q11EdgeS001G031082P00LogP6 q11EdgeS001G031082P00LogP5_exact hBridge19
def q11EdgeS001G031082P00LogPositive : QI := ⟨((842852691353 : Rat) / 549755813888), ((421426345677 : Rat) / 274877906944)⟩
theorem q11EdgeS001G031082P00LogPositive_exact : logPos q11EdgeS001G031082P00LogArgument q11EdgeS001G031082P00LogK = q11EdgeS001G031082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P00LogArgument q11EdgeS001G031082P00LogK q11EdgeS001G031082P00LogDown q11EdgeS001G031082P00LogUp q11EdgeS001G031082P00LogY q11EdgeS001G031082P00LogH0 q11EdgeS001G031082P00LogP6 q11EdgeS001G031082P00LogPositive
    q11EdgeS001G031082P00LogDown_exact q11EdgeS001G031082P00LogUp_exact q11EdgeS001G031082P00LogY_exact q11EdgeS001G031082P00LogH0_exact q11EdgeS001G031082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P00LogDown = N3.frac (318356803553) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G031082P00LogUp = N3.frac (1273427214213) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P00LogY = N3.frac (43478896609) (593234710497) := rfl
  have hBridge7 : q11EdgeS001G031082P00LogH0 = N3.frac (2082119751005613534102089247293026501008388437250558788997096557059257109182743545689128099274981878228325607765781787148) (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865) := rfl
  have hBridge8 : q11EdgeS001G031082P00LogP6 = N3.frac (45639635819370733032361367512056019328995271149447807039457818605464035915081803050187300107373851661702136944986764476145649281) (1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318356803553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318356803552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (593234710497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593234710496 rfl
  have hInt15 : (0 : Int) * 593234710497 ≤ (43478896609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43478896609 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G031082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43478896609 : Int) * (2082119751005613534102089247293026501008388437250558788997096557059257109182743545689128099274981878228325607765781787148 : Int) * (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 : Int) = (90528269381529894627835834033944132364040755104928129814281008005569308936504731109979668283733624943837997195235513811463136981132 : Int) * 593234710497 * 2078386288673594749167175202939570953515687895061668946655816929952016199980117205527019830836136422353257821714533708865 := rfl
  have hBridge21 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0) = N3.frac (90528269381529894627835834033944132364040755104928129814281008005569308936504731109979668283733624943837997195235513811463136981132) (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (90528269381529894627835834033944132364040755104928129814281008005569308936504731109979668283733624943837997195235513811463136981132 : Int) * (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 : Int) = (181056538763059789255671668067888264728081510209856259628562016011138617873009462219959336567467249887675994390471027622926273962264 : Int) * 1 * 1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) = N3.frac (181056538763059789255671668067888264728081510209856259628562016011138617873009462219959336567467249887675994390471027622926273962264) (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1127055235804413449273620092706182330503361845872980048519312080582453238936441683555231560574370072341398991262678340316678192431430964197008475598702177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43478896609 : Int) * (45639635819370733032361367512056019328995271149447807039457818605464035915081803050187300107373851661702136944986764476145649281 : Int) * (1127055235804413449273620092706182330503361845872980048519312080582453238936441683555231560574370072341398991262678340316678192431430964197008475598702177 : Int) = (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129 : Int) * 593234710497 * 1899847085583022355079084941324281437721663271060645461561362932028127386070282995879153651718104470720368114189837926989013745871159717709441 := rfl
  have hBridge31 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) = N3.frac (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129) (1127055235804413449273620092706182330503361845872980048519312080582453238936441683555231560574370072341398991262678340316678192431430964197008475598702177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (593234710497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43478896609 : Int) * (43478896609 : Int) * (351927421738459401987009 : Int) = (1890414450336111698881 : Int) * 593234710497 * 593234710497 := rfl
  have hBridge36 : (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) = N3.frac (1890414450336111698881) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G031082P00LogY ^ 2) = (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogY) := pow_two q11EdgeS001G031082P00LogY
  have hBridge38 : (q11EdgeS001G031082P00LogY ^ 2) = N3.frac (1890414450336111698881) (351927421738459401987009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 351927421738459401987009 - (1890414450336111698881 : Int) * 1) * (351927421738459401987009 : Int) = (350037007288123290288128 : Int) * 1 * 351927421738459401987009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2)) = N3.frac (350037007288123290288128) (351927421738459401987009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1127055235804413449273620092706182330503361845872980048519312080582453238936441683555231560574370072341398991262678340316678192431430964197008475598702177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (351927421738459401987009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1121001142339440355379346219812704904348683649509956298856226908754404233684470791118106845521974407069098678237822919541088407606531440428771445187805184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350037007288123290288128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129 : Int) * 351927421738459401987009 * (1121001142339440355379346219812704904348683649509956298856226908754404233684470791118106845521974407069098678237822919541088407606531440428771445187805184 : Int) = (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129 : Int) * 1127055235804413449273620092706182330503361845872980048519312080582453238936441683555231560574370072341398991262678340316678192431430964197008475598702177 * (350037007288123290288128 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))) = N3.frac (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129) (1121001142339440355379346219812704904348683649509956298856226908754404233684470791118106845521974407069098678237822919541088407606531440428771445187805184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1121001142339440355379346219812704904348683649509956298856226908754404233684470791118106845521974407069098678237822919541088407606531440428771445187805184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129 : Int) * (560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592 : Int) = (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129 : Int) * 1 * 1121001142339440355379346219812704904348683649509956298856226908754404233684470791118106845521974407069098678237822919541088407606531440428771445187805184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2)))) = N3.frac (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129) (560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G031082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G031082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G031082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G031082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1273427214213 : Int) * 274877906944 - (318356803553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G031082P00LogUp - q11EdgeS001G031082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273427214212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318356803553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1273427214212 : Int) = (1 : Int) * 1099511627776 * (318356803553 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G031082P00LogUp - q11EdgeS001G031082P00LogDown) / q11EdgeS001G031082P00LogDown) = N3.frac (1) (1273427214212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (71930906633447422803508049104648564695707200843555529176607893311740938328086875763411855920993357786933831853593637337219839488085767427512834399550832640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((181056538763059789255671668067888264728081510209856259628562016011138617873009462219959336567467249887675994390471027622926273962264 : Int) * 560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592 - (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129 : Int) * 1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905) * (71930906633447422803508049104648564695707200843555529176607893311740938328086875763411855920993357786933831853593637337219839488085767427512834399550832640 : Int) = (10562748163094334751953900905244501515112754449447460420328367402811315645794782667758860467973238091002971150770454906706628461964289294795294564439057077 : Int) * 1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 * 560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) = N3.frac (10562748163094334751953900905244501515112754449447460420328367402811315645794782667758860467973238091002971150770454906706628461964289294795294564439057077) (71930906633447422803508049104648564695707200843555529176607893311740938328086875763411855920993357786933831853593637337219839488085767427512834399550832640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G031082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (71930906633447422803508049104648564695707200843555529176607893311740938328086875763411855920993357786933831853593637337219839488085767427512834399550832640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6859865821213476448393635664429527730532379230838349263821400958227247078713119102803407280062995699590094743117679342004760693367554419280322494464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10562748163094334751953900905244501515112754449447460420328367402811315645794782667758860467973238091002971150770454906706628461964289294795294564439057077 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 71930906633447422803508049104648564695707200843555529176607893311740938328086875763411855920993357786933831853593637337219839488085767427512834399550832640) * (6859865821213476448393635664429527730532379230838349263821400958227247078713119102803407280062995699590094743117679342004760693367554419280322494464000000000000000000000 : Int) = (10517135469368346393968067886337750323559923547117343418181863996772122988603978846619649058378211506945144882832389998732737524866768823742157514058638692124009626088101 : Int) * 71930906633447422803508049104648564695707200843555529176607893311740938328086875763411855920993357786933831853593637337219839488085767427512834399550832640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) + ((q11EdgeS001G031082P00LogK : Rat) * L2.lo)) = N3.frac (10517135469368346393968067886337750323559923547117343418181863996772122988603978846619649058378211506945144882832389998732737524866768823742157514058638692124009626088101) (6859865821213476448393635664429527730532379230838349263821400958227247078713119102803407280062995699590094743117679342004760693367554419280322494464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((181056538763059789255671668067888264728081510209856259628562016011138617873009462219959336567467249887675994390471027622926273962264 : Int) * 560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592 + (1984361007062833100954580949182535225421490950156761789710368878563647380019704418596394459453362294909250057185438653531770731913774188129 : Int) * 1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905) * (215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920 : Int) = (31688244489284532213837141097221239572669133900465955809016722915012023921420842011759196576322033496742692541278444842663918173656087347849457299442030561 : Int) * 1232970888262214251150488513371133597994269352774716493531018492741115658496658887576950257657253303960732223329622244955875957455905 * 560500571169720177689673109906352452174341824754978149428113454377202116842235395559053422760987203534549339118911459770544203803265720214385722593902592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) = N3.frac (31688244489284532213837141097221239572669133900465955809016722915012023921420842011759196576322033496742692541278444842663918173656087347849457299442030561) (215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273427214212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((31688244489284532213837141097221239572669133900465955809016722915012023921420842011759196576322033496742692541278444842663918173656087347849457299442030561 : Int) * 1273427214212 + (1 : Int) * 215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920) * (215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920 : Int) = (31688244489453990442381342072620806885928419580908586147115362729264424561033459776488689518639177242024506189844822192021169238299914170259242878228682721 : Int) * 215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920 * 1273427214212 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) + ((q11EdgeS001G031082P00LogUp - q11EdgeS001G031082P00LogDown) / q11EdgeS001G031082P00LogDown)) = N3.frac (31688244489453990442381342072620806885928419580908586147115362729264424561033459776488689518639177242024506189844822192021169238299914170259242878228682721) (215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G031082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20579597463640429345180906993288583191597137692515047791464202874681741236139357308410221840188987098770284229353038026014282080102663257840967483392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((31688244489453990442381342072620806885928419580908586147115362729264424561033459776488689518639177242024506189844822192021169238299914170259242878228682721 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920) * (20579597463640429345180906993288583191597137692515047791464202874681741236139357308410221840188987098770284229353038026014282080102663257840967483392000000000000000000000 : Int) = (31551406408121345695399765716192509973118430741067653754826401748110921845022290308501616256315968465499060735023985183521104462601615685808598990029006943849930051512337 : Int) * 215792719900342268410524147313945694087121602530666587529823679935222814984260627290235567762980073360801495560780912011659518464257302282538503198652497920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) + ((q11EdgeS001G031082P00LogUp - q11EdgeS001G031082P00LogDown) / q11EdgeS001G031082P00LogDown)) + ((q11EdgeS001G031082P00LogK : Rat) * L2.hi)) = N3.frac (31551406408121345695399765716192509973118430741067653754826401748110921845022290308501616256315968465499060735023985183521104462601615685808598990029006943849930051512337) (20579597463640429345180906993288583191597137692515047791464202874681741236139357308410221840188987098770284229353038026014282080102663257840967483392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6859865821213476448393635664429527730532379230838349263821400958227247078713119102803407280062995699590094743117679342004760693367554419280322494464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1685705382706 : Int) * 6859865821213476448393635664429527730532379230838349263821400958227247078713119102803407280062995699590094743117679342004760693367554419280322494464000000000000000000000 ≤ (10517135469368346393968067886337750323559923547117343418181863996772122988603978846619649058378211506945144882832389998732737524866768823742157514058638692124009626088101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5424040397138842830983975411318249924016631214593095171229500800311736302864344803914295086517312989211510074369427259719028646010828371265746352341534832021045694693376 rfl
  have hInt114 : (10517135469368346393968067886337750323559923547117343418181863996772122988603978846619649058378211506945144882832389998732737524866768823742157514058638692124009626088101 : Int) * 1099511627776 < ((1685705382706 : Int)+1) * 6859865821213476448393635664429527730532379230838349263821400958227247078713119102803407280062995699590094743117679342004760693367554419280322494464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435825424074633617409660253111277806515748016245254092591900157915510775848774298889112193545682710378584668748252082285732047356726048014576142122465167978954305306623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) + ((q11EdgeS001G031082P00LogK : Rat) * L2.lo))) = N3.frac (1685705382706) 1099511627776 := root129_rdn_cert (1685705382706 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20579597463640429345180906993288583191597137692515047791464202874681741236139357308410221840188987098770284229353038026014282080102663257840967483392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1685705382708 : Int)-1) * 20579597463640429345180906993288583191597137692515047791464202874681741236139357308410221840188987098770284229353038026014282080102663257840967483392000000000000000000000 < (31551406408121345695399765716192509973118430741067653754826401748110921845022290308501616256315968465499060735023985183521104462601615685808598990029006943849930051512337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13621724924632848388961272037499286411160425443776167610297439532937049345570864642327437943509579044579434880266463237128181602231748170368991787099623202069185415872511 rfl
  have hInt118 : (31551406408121345695399765716192509973118430741067653754826401748110921845022290308501616256315968465499060735023985183521104462601615685808598990029006943849930051512337 : Int) * 1099511627776 ≤ (1685705382708 : Int) * 20579597463640429345180906993288583191597137692515047791464202874681741236139357308410221840188987098770284229353038026014282080102663257840967483392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6957872539007580956219634955789296780436712248738880181166763341744691890568492666082783896679408054190849349086574788886100477870915087471975696292376797930814584127488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) + ((q11EdgeS001G031082P00LogUp - q11EdgeS001G031082P00LogDown) / q11EdgeS001G031082P00LogDown)) + ((q11EdgeS001G031082P00LogK : Rat) * L2.hi))) = N3.frac (1685705382708) 1099511627776 := root129_rup_cert (1685705382708 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G031082P00LogPositive.lo = N3.frac (842852691353) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G031082P00LogPositive.hi = N3.frac (421426345677) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1685705382706 : Int) * 549755813888 = (842852691353 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) + ((q11EdgeS001G031082P00LogK : Rat) * L2.lo))) = q11EdgeS001G031082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1685705382708 : Int) * 274877906944 = (421426345677 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082P00LogY * q11EdgeS001G031082P00LogP6) / ((1 : Rat) - (q11EdgeS001G031082P00LogY ^ 2))))) + ((q11EdgeS001G031082P00LogUp - q11EdgeS001G031082P00LogDown) / q11EdgeS001G031082P00LogDown)) + ((q11EdgeS001G031082P00LogK : Rat) * L2.hi))) = q11EdgeS001G031082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G031082P00LogValue : QI := ⟨((842852691353 : Rat) / 549755813888), ((421426345677 : Rat) / 274877906944)⟩
theorem q11EdgeS001G031082P00LogValue_exact : logI q11EdgeS001G031082P00LogArgument = q11EdgeS001G031082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P00LogArgument q11EdgeS001G031082P00LogK q11EdgeS001G031082P00LogPositive q11EdgeS001G031082P00LogValue q11EdgeS001G031082P00LogK_exact q11EdgeS001G031082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P00LogArgument = N3.frac (186426562726782572043104225233588876507281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (186426562726782572043104225233588876507281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186426562726782572043104225233588876507280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P00LogPositive.lo = N3.frac (842852691353) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G031082P00LogPositive.hi = N3.frac (421426345677) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G031082P00LogValue.lo = N3.frac (842852691353) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G031082P00LogValue.hi = N3.frac (421426345677) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (842852691353 : Int) * 549755813888 = (842852691353 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G031082P00LogPositive.lo = q11EdgeS001G031082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421426345677 : Int) * 274877906944 = (421426345677 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G031082P00LogPositive.hi = q11EdgeS001G031082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P00AtanMagnitude : Rat := ((143679601284586033053 : Rat) / 8380614530000000000)
def q11EdgeS001G031082P00AtanReduced : Rat := ((8380614530000000000 : Rat) / 143679601284586033053)
def q11EdgeS001G031082P00AtanRatio : Rat := ((8380614530000000000 : Rat) / 143679601284586033053)
def q11EdgeS001G031082P00AtanDown : Rat := ((16033213903 : Rat) / 274877906944)
def q11EdgeS001G031082P00AtanUp : Rat := ((64132855613 : Rat) / 1099511627776)
def q11EdgeS001G031082P00AtanIndex : Nat := 0
theorem q11EdgeS001G031082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P00AtanArgument = q11EdgeS001G031082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P00AtanArgument = N3.frac (143679601284586033053) (8380614530000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt5 : (0 : Int) * 8380614530000000000 ≤ (143679601284586033053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143679601284586033053 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P00AtanMagnitude = N3.frac (143679601284586033053) (8380614530000000000) := rfl
  have hInt8 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143679601284586033053 : Int) * 8380614530000000000 = (143679601284586033053 : Int) * 8380614530000000000 := rfl
  have hBridge11 : q11EdgeS001G031082P00AtanArgument = q11EdgeS001G031082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P00AtanMagnitude = q11EdgeS001G031082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P00AtanMagnitude = N3.frac (143679601284586033053) (8380614530000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt5 : (1 : Int) * 8380614530000000000 < (143679601284586033053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135298986754586033052 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8380614530000000000 * (143679601284586033053 : Int) = (8380614530000000000 : Int) * 1 * (143679601284586033053 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P00AtanMagnitude) = N3.frac (8380614530000000000) (143679601284586033053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P00AtanReduced = N3.frac (8380614530000000000) (143679601284586033053) := rfl
  have hInt14 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8380614530000000000 : Int) * 143679601284586033053 = (8380614530000000000 : Int) * 143679601284586033053 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P00AtanMagnitude) = q11EdgeS001G031082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P00AtanIndex_exact : atIdx q11EdgeS001G031082P00AtanReduced = q11EdgeS001G031082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P00AtanReduced = N3.frac (8380614530000000000) (143679601284586033053) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (143679601284586033053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143679601284586033052 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8380614530000000000 : Int) * 8 < (1 : Int) * 143679601284586033053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76634685044586033052 rfl
  have hBridge13 : q11EdgeS001G031082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P00AtanIndex]
theorem q11EdgeS001G031082P00AtanRatio_exact : (q11EdgeS001G031082P00AtanReduced - (q11EdgeS001G031082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P00AtanReduced * ((q11EdgeS001G031082P00AtanIndex : Rat) / 4)) = q11EdgeS001G031082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P00AtanReduced = N3.frac (8380614530000000000) (143679601284586033053) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8380614530000000000 : Int) * 1 - (0 : Int) * 143679601284586033053) * (143679601284586033053 : Int) = (8380614530000000000 : Int) * 143679601284586033053 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P00AtanReduced - ((q11EdgeS001G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8380614530000000000) (143679601284586033053) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8380614530000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 143679601284586033053 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P00AtanReduced * ((q11EdgeS001G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P00AtanReduced * ((q11EdgeS001G031082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8380614530000000000 : Int) * 1 * (143679601284586033053 : Int) = (8380614530000000000 : Int) * 143679601284586033053 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P00AtanReduced - ((q11EdgeS001G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P00AtanReduced * ((q11EdgeS001G031082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8380614530000000000) (143679601284586033053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P00AtanRatio = N3.frac (8380614530000000000) (143679601284586033053) := rfl
  have hInt35 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (143679601284586033053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8380614530000000000 : Int) * 143679601284586033053 = (8380614530000000000 : Int) * 143679601284586033053 := rfl
  have hBridge38 : ((q11EdgeS001G031082P00AtanReduced - ((q11EdgeS001G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P00AtanReduced * ((q11EdgeS001G031082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P00AtanDown_exact : rdn q11EdgeS001G031082P00AtanRatio = q11EdgeS001G031082P00AtanDown := by
  have hBridge1 : q11EdgeS001G031082P00AtanRatio = N3.frac (8380614530000000000) (143679601284586033053) := rfl
  have hInt2 : 0 < (143679601284586033053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64132855612 : Int) * 143679601284586033053 ≤ (8380614530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69411406300091456564 rfl
  have hInt4 : (8380614530000000000 : Int) * 1099511627776 < ((64132855612 : Int)+1) * 143679601284586033053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74268194984494576488 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P00AtanRatio) = N3.frac (64132855612) 1099511627776 := root129_rdn_cert (64132855612 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64132855612 : Int) * 274877906944 = (16033213903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P00AtanRatio) = q11EdgeS001G031082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P00AtanUp_exact : rup q11EdgeS001G031082P00AtanRatio = q11EdgeS001G031082P00AtanUp := by
  have hBridge1 : q11EdgeS001G031082P00AtanRatio = N3.frac (8380614530000000000) (143679601284586033053) := rfl
  have hInt2 : 0 < (143679601284586033053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64132855613 : Int)-1) * 143679601284586033053 < (8380614530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69411406300091456563 rfl
  have hInt4 : (8380614530000000000 : Int) * 1099511627776 ≤ (64132855613 : Int) * 143679601284586033053 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74268194984494576489 rfl
  have hBridge5 : (rup q11EdgeS001G031082P00AtanRatio) = N3.frac (64132855613) 1099511627776 := root129_rup_cert (64132855613 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P00AtanUp = N3.frac (64132855613) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64132855613 : Int) * 1099511627776 = (64132855613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P00AtanRatio) = q11EdgeS001G031082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P00AtanH0 : Rat := ((1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459 : Rat) / (495 * 2 ^ 380))
def q11EdgeS001G031082P00AtanH1 : Rat := ((5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229 : Rat) / (495 * 2 ^ 304))
def q11EdgeS001G031082P00AtanH2 : Rat := ((42601050803773836534551774005991647355912845173149369143787446274364979 : Rat) / (495 * 2 ^ 228))
def q11EdgeS001G031082P00AtanH3 : Rat := ((563698662857347616512861659893767765315634917759 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G031082P00AtanH4 : Rat := ((828822925452523385169815 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G031082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P00AtanP1 : Rat := ((257063948059352493409 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G031082P00AtanP2 : Rat := ((66081873391861476562245755937865388441281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G031082P00AtanP3 : Rat := ((16987267269270186189145192529533818652809638118378355336016929 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G031082P00AtanP4 : Rat := ((4366813990978009809113018090893512889360478876595116686176104860424896758784920961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G031082P00AtanP5 : Rat := ((1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G031082P00AtanP6 : Rat := ((288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G031082P00AtanH6_exact : hsum (-q11EdgeS001G031082P00AtanDown ^ 2) 6 0 = q11EdgeS001G031082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge8 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (-257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P00AtanH5_exact : hsum (-q11EdgeS001G031082P00AtanDown ^ 2) 5 1 = q11EdgeS001G031082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge8 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (-257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-257063948059352493409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH6)) = q11EdgeS001G031082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P00AtanDown ^ 2) 5 0 q11EdgeS001G031082P00AtanH6 q11EdgeS001G031082P00AtanH5 q11EdgeS001G031082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8778d205ee70873 : q11EdgeS001G031082P00AtanH4 = N3.frac (828822925452523385169815) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanH4_exact : hsum (-q11EdgeS001G031082P00AtanDown ^ 2) 4 2 = q11EdgeS001G031082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge8 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (-257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P00AtanH4 = N3.frac (828822925452523385169815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d8778d205ee70873
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-257063948059352493409 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-257063948059352493409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH5) = N3.frac (-257063948059352493409) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-257063948059352493409 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828822925452523385169815 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH5)) = N3.frac (828822925452523385169815) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828822925452523385169815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828822925452523385169815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH5)) = q11EdgeS001G031082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P00AtanDown ^ 2) 4 1 q11EdgeS001G031082P00AtanH5 q11EdgeS001G031082P00AtanH4 q11EdgeS001G031082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_23e3bb29efcf6c16 : q11EdgeS001G031082P00AtanH3 = N3.frac (563698662857347616512861659893767765315634917759) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanH3_exact : hsum (-q11EdgeS001G031082P00AtanDown ^ 2) 3 3 = q11EdgeS001G031082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge8 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (-257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P00AtanH3 = N3.frac (563698662857347616512861659893767765315634917759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_23e3bb29efcf6c16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P00AtanH4 = N3.frac (828822925452523385169815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d8778d205ee70873
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-257063948059352493409 : Int) * (828822925452523385169815 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-213060493458928055174226286890329813133249335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH4) = N3.frac (-213060493458928055174226286890329813133249335) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-213060493458928055174226286890329813133249335 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563698662857347616512861659893767765315634917759 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH4)) = N3.frac (563698662857347616512861659893767765315634917759) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563698662857347616512861659893767765315634917759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563698662857347616512861659893767765315634917759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH4)) = q11EdgeS001G031082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P00AtanDown ^ 2) 3 2 q11EdgeS001G031082P00AtanH4 q11EdgeS001G031082P00AtanH3 q11EdgeS001G031082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a23ff5c7973d66a : q11EdgeS001G031082P00AtanH2 = N3.frac (42601050803773836534551774005991647355912845173149369143787446274364979) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanH2_exact : hsum (-q11EdgeS001G031082P00AtanDown ^ 2) 2 4 = q11EdgeS001G031082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge8 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (-257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P00AtanH2 = N3.frac (42601050803773836534551774005991647355912845173149369143787446274364979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3a23ff5c7973d66a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P00AtanH3 = N3.frac (563698662857347616512861659893767765315634917759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_23e3bb29efcf6c16
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-257063948059352493409 : Int) * (563698662857347616512861659893767765315634917759 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-20700943398555380040155578369489526225678318430979533256134472078633 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH3) = N3.frac (-20700943398555380040155578369489526225678318430979533256134472078633) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-20700943398555380040155578369489526225678318430979533256134472078633 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42601050803773836534551774005991647355912845173149369143787446274364979 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH3)) = N3.frac (42601050803773836534551774005991647355912845173149369143787446274364979) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42601050803773836534551774005991647355912845173149369143787446274364979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42601050803773836534551774005991647355912845173149369143787446274364979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH3)) = q11EdgeS001G031082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P00AtanDown ^ 2) 2 3 q11EdgeS001G031082P00AtanH3 q11EdgeS001G031082P00AtanH2 q11EdgeS001G031082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b8e447422523012 : q11EdgeS001G031082P00AtanH1 = N3.frac (5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanH1_exact : hsum (-q11EdgeS001G031082P00AtanDown ^ 2) 1 5 = q11EdgeS001G031082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge8 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (-257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P00AtanH1 = N3.frac (5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b8e447422523012
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P00AtanH2 = N3.frac (42601050803773836534551774005991647355912845173149369143787446274364979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3a23ff5c7973d66a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-257063948059352493409 : Int) * (42601050803773836534551774005991647355912845173149369143787446274364979 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-10951194311095154305725978221627616091794593900323389846129166008005305072973281021757923411 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH2) = N3.frac (-10951194311095154305725978221627616091794593900323389846129166008005305072973281021757923411) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-10951194311095154305725978221627616091794593900323389846129166008005305072973281021757923411 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH2)) = N3.frac (5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH2)) = q11EdgeS001G031082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P00AtanDown ^ 2) 1 4 q11EdgeS001G031082P00AtanH2 q11EdgeS001G031082P00AtanH1 q11EdgeS001G031082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0ad2b96d4e560c5a : q11EdgeS001G031082P00AtanH0 = N3.frac (1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanH0_exact : hsum (-q11EdgeS001G031082P00AtanDown ^ 2) 0 6 = q11EdgeS001G031082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge8 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (-257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P00AtanH0 = N3.frac (1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0ad2b96d4e560c5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P00AtanH1 = N3.frac (5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b8e447422523012
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-257063948059352493409 : Int) * (5366823783211948113442970639179130729084081965377748311833281620287561326302235623302411149229 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-1379616910251293876033153500608644723585732407743915631847097063980303133906327254856395346114045260640422337931661 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH1) = N3.frac (-1379616910251293876033153500608644723585732407743915631847097063980303133906327254856395346114045260640422337931661) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-1379616910251293876033153500608644723585732407743915631847097063980303133906327254856395346114045260640422337931661 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH1)) = N3.frac (1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P00AtanDown ^ 2)) * q11EdgeS001G031082P00AtanH1)) = q11EdgeS001G031082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P00AtanDown ^ 2) 0 5 q11EdgeS001G031082P00AtanH1 q11EdgeS001G031082P00AtanH0 q11EdgeS001G031082P00AtanH1_exact hBridge33
theorem q11EdgeS001G031082P00AtanP0_exact : (q11EdgeS001G031082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9419a16ba12f2c6c : q11EdgeS001G031082P00AtanP1 = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanP1_exact : (q11EdgeS001G031082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P00AtanP1 = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9419a16ba12f2c6c
  have hBridge2 : q11EdgeS001G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge10 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (257063948059352493409 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P00AtanP0 * (q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (257063948059352493409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (257063948059352493409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P00AtanP0 * (q11EdgeS001G031082P00AtanDown ^ 2)) = q11EdgeS001G031082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00AtanDown ^ 2) 0 q11EdgeS001G031082P00AtanP0 q11EdgeS001G031082P00AtanP1 q11EdgeS001G031082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8535f3d9ad08a5ca : q11EdgeS001G031082P00AtanP2 = N3.frac (66081873391861476562245755937865388441281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanP2_exact : (q11EdgeS001G031082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P00AtanP2 = N3.frac (66081873391861476562245755937865388441281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8535f3d9ad08a5ca
  have hBridge2 : q11EdgeS001G031082P00AtanP1 = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9419a16ba12f2c6c
  have hBridge3 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge10 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (257063948059352493409 : Int) * (257063948059352493409 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (66081873391861476562245755937865388441281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P00AtanP1 * (q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (66081873391861476562245755937865388441281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66081873391861476562245755937865388441281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (66081873391861476562245755937865388441281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P00AtanP1 * (q11EdgeS001G031082P00AtanDown ^ 2)) = q11EdgeS001G031082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00AtanDown ^ 2) 1 q11EdgeS001G031082P00AtanP1 q11EdgeS001G031082P00AtanP2 q11EdgeS001G031082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_193744cd59fcf772 : q11EdgeS001G031082P00AtanP3 = N3.frac (16987267269270186189145192529533818652809638118378355336016929) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanP3_exact : (q11EdgeS001G031082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P00AtanP3 = N3.frac (16987267269270186189145192529533818652809638118378355336016929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_193744cd59fcf772
  have hBridge2 : q11EdgeS001G031082P00AtanP2 = N3.frac (66081873391861476562245755937865388441281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8535f3d9ad08a5ca
  have hBridge3 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge10 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66081873391861476562245755937865388441281 : Int) * (257063948059352493409 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (16987267269270186189145192529533818652809638118378355336016929 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P00AtanP2 * (q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (16987267269270186189145192529533818652809638118378355336016929) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16987267269270186189145192529533818652809638118378355336016929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (16987267269270186189145192529533818652809638118378355336016929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P00AtanP2 * (q11EdgeS001G031082P00AtanDown ^ 2)) = q11EdgeS001G031082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00AtanDown ^ 2) 2 q11EdgeS001G031082P00AtanP2 q11EdgeS001G031082P00AtanP3 q11EdgeS001G031082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_150e0ae34a928ff0 : q11EdgeS001G031082P00AtanP4 = N3.frac (4366813990978009809113018090893512889360478876595116686176104860424896758784920961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanP4_exact : (q11EdgeS001G031082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P00AtanP4 = N3.frac (4366813990978009809113018090893512889360478876595116686176104860424896758784920961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_150e0ae34a928ff0
  have hBridge2 : q11EdgeS001G031082P00AtanP3 = N3.frac (16987267269270186189145192529533818652809638118378355336016929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_193744cd59fcf772
  have hBridge3 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge10 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16987267269270186189145192529533818652809638118378355336016929 : Int) * (257063948059352493409 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4366813990978009809113018090893512889360478876595116686176104860424896758784920961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P00AtanP3 * (q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (4366813990978009809113018090893512889360478876595116686176104860424896758784920961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4366813990978009809113018090893512889360478876595116686176104860424896758784920961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4366813990978009809113018090893512889360478876595116686176104860424896758784920961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P00AtanP3 * (q11EdgeS001G031082P00AtanDown ^ 2)) = q11EdgeS001G031082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00AtanDown ^ 2) 3 q11EdgeS001G031082P00AtanP3 q11EdgeS001G031082P00AtanP4 q11EdgeS001G031082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9ff248c6f407134 : q11EdgeS001G031082P00AtanP5 = N3.frac (1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanP5_exact : (q11EdgeS001G031082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P00AtanP5 = N3.frac (1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e9ff248c6f407134
  have hBridge2 : q11EdgeS001G031082P00AtanP4 = N3.frac (4366813990978009809113018090893512889360478876595116686176104860424896758784920961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_150e0ae34a928ff0
  have hBridge3 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge10 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4366813990978009809113018090893512889360478876595116686176104860424896758784920961 : Int) * (257063948059352493409 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P00AtanP4 * (q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P00AtanP4 * (q11EdgeS001G031082P00AtanDown ^ 2)) = q11EdgeS001G031082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00AtanDown ^ 2) 4 q11EdgeS001G031082P00AtanP4 q11EdgeS001G031082P00AtanP5 q11EdgeS001G031082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94a97f52aae5c1f9 : q11EdgeS001G031082P00AtanP6 = N3.frac (288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanP6_exact : (q11EdgeS001G031082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P00AtanP6 = N3.frac (288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_94a97f52aae5c1f9
  have hBridge2 : q11EdgeS001G031082P00AtanP5 = N3.frac (1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e9ff248c6f407134
  have hBridge3 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16033213903 : Int) * (16033213903 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257063948059352493409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P00AtanDown ^ 2) = (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanDown) := pow_two q11EdgeS001G031082P00AtanDown
  have hBridge10 : (q11EdgeS001G031082P00AtanDown ^ 2) = N3.frac (257063948059352493409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1122550444961624881331170121299827025303746881874769861617301926160666103447317014917901512186338446049 : Int) * (257063948059352493409 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P00AtanP5 * (q11EdgeS001G031082P00AtanDown ^ 2)) = N3.frac (288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P00AtanP5 * (q11EdgeS001G031082P00AtanDown ^ 2)) = q11EdgeS001G031082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P00AtanDown ^ 2) 5 q11EdgeS001G031082P00AtanP5 q11EdgeS001G031082P00AtanP6 q11EdgeS001G031082P00AtanP5_exact hBridge19
def q11EdgeS001G031082P00AtanSeries : QI := ⟨((19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Rat) / (6435 * 2 ^ 494)), ((19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS001G031082P00AtanShifted : QI := ⟨((19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Rat) / (6435 * 2 ^ 494)), ((19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS001G031082P00AtanPositive : QI := ⟨((9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259 : Rat) / (122737884521484375 * 2 ^ 494)), ((9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS001G031082P00AtanValue : QI := ⟨((1663048553669 : Rat) / 1099511627776), ((1663048553671 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b5bed07de301313e : q11EdgeS001G031082P00AtanSeries.lo = N3.frac (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc1bb829d3d35859 : q11EdgeS001G031082P00AtanSeries.hi = N3.frac (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanSeries_exact : atser q11EdgeS001G031082P00AtanRatio = q11EdgeS001G031082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P00AtanRatio q11EdgeS001G031082P00AtanDown q11EdgeS001G031082P00AtanUp q11EdgeS001G031082P00AtanH0 q11EdgeS001G031082P00AtanP6 q11EdgeS001G031082P00AtanSeries
    q11EdgeS001G031082P00AtanDown_exact q11EdgeS001G031082P00AtanUp_exact q11EdgeS001G031082P00AtanH0_exact q11EdgeS001G031082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P00AtanDown = N3.frac (16033213903) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G031082P00AtanUp = N3.frac (64132855613) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P00AtanH0 = N3.frac (1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0ad2b96d4e560c5a
  have hBridge7 : q11EdgeS001G031082P00AtanP6 = N3.frac (288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_94a97f52aae5c1f9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16033213903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16033213903 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (16033213903 : Int) * (1217619949790702906753849649597584407371068701272280840657803230129871714171788626035772466914388032376814631112185459 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (19522361107554459784708334800699668675477834381206886962955218414756567663265563529334014891876373711440758478401708253953236477 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanH0) = N3.frac (19522361107554459784708334800699668675477834381206886962955218414756567663265563529334014891876373711440758478401708253953236477) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16033213903 : Int) * (288567249277618168375876944868111108612382786679598695248233878021898065514757661442277253904438576783691727250966574591041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4626660433068374323929505162276563527952798733349225007114643449296302202460017389112086699281305622697819225026281253921365100443023 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanP6) = N3.frac (4626660433068374323929505162276563527952798733349225007114643449296302202460017389112086699281305622697819225026281253921365100443023) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4626660433068374323929505162276563527952798733349225007114643449296302202460017389112086699281305622697819225026281253921365100443023 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4626660433068374323929505162276563527952798733349225007114643449296302202460017389112086699281305622697819225026281253921365100443023 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanP6) / (13 : Rat)) = N3.frac (4626660433068374323929505162276563527952798733349225007114643449296302202460017389112086699281305622697819225026281253921365100443023) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((19522361107554459784708334800699668675477834381206886962955218414756567663265563529334014891876373711440758478401708253953236477 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4626660433068374323929505162276563527952798733349225007114643449296302202460017389112086699281305622697819225026281253921365100443023 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanH0) - ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanP6) / (13 : Rat))) = N3.frac (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((19522361107554459784708334800699668675477834381206886962955218414756567663265563529334014891876373711440758478401708253953236477 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4626660433068374323929505162276563527952798733349225007114643449296302202460017389112086699281305622697819225026281253921365100443023 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (19175882702244968291220791165129357307357731895982020246045292323475691430429242822060187352799295617229736792740571867117657332373816734736674054606721 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanH0) + ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanP6) / (13 : Rat))) = N3.frac (19175882702244968291220791165129357307357731895982020246045292323475691430429242822060187352799295617229736792740571867117657332373816734736674054606721) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64132855613 : Int) * 274877906944 - (16033213903 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G031082P00AtanUp - q11EdgeS001G031082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((19175882702244968291220791165129357307357731895982020246045292323475691430429242822060187352799295617229736792740571867117657332373816734736674054606721 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanH0) + ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P00AtanUp - q11EdgeS001G031082P00AtanDown)) = N3.frac (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P00AtanSeries.lo = N3.frac (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5bed07de301313e
  have hBridge52 : q11EdgeS001G031082P00AtanSeries.hi = N3.frac (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc1bb829d3d35859
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanH0) - ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanP6) / (13 : Rat))) = q11EdgeS001G031082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanH0) + ((q11EdgeS001G031082P00AtanDown * q11EdgeS001G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P00AtanUp - q11EdgeS001G031082P00AtanDown)) = q11EdgeS001G031082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8ad8cd057d36ae03 : q11EdgeS001G031082P00AtanShifted.lo = N3.frac (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_deec264fb6e300b1 : q11EdgeS001G031082P00AtanShifted.hi = N3.frac (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanShifted_exact : atanS q11EdgeS001G031082P00AtanReduced = q11EdgeS001G031082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P00AtanReduced q11EdgeS001G031082P00AtanRatio q11EdgeS001G031082P00AtanIndex q11EdgeS001G031082P00AtanSeries q11EdgeS001G031082P00AtanShifted
    q11EdgeS001G031082P00AtanIndex_exact q11EdgeS001G031082P00AtanRatio_exact q11EdgeS001G031082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P00AtanSeries.lo = N3.frac (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5bed07de301313e
  have hBridge5 : q11EdgeS001G031082P00AtanSeries.hi = N3.frac (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc1bb829d3d35859
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P00AtanSeries.lo) = N3.frac (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P00AtanSeries.hi) = N3.frac (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P00AtanShifted.lo = N3.frac (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ad8cd057d36ae03
  have hBridge17 : q11EdgeS001G031082P00AtanShifted.hi = N3.frac (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_deec264fb6e300b1
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P00AtanSeries.lo) = q11EdgeS001G031082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P00AtanSeries.hi) = q11EdgeS001G031082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_81a52f85be323f29 : q11EdgeS001G031082P00AtanPositive.lo = N3.frac (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16fd0abae36cc4d3 : q11EdgeS001G031082P00AtanPositive.hi = N3.frac (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P00AtanPositive_exact : atanP q11EdgeS001G031082P00AtanMagnitude = q11EdgeS001G031082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P00AtanMagnitude q11EdgeS001G031082P00AtanReduced q11EdgeS001G031082P00AtanShifted q11EdgeS001G031082P00AtanPositive
    q11EdgeS001G031082P00AtanReduced_exact q11EdgeS001G031082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P00AtanMagnitude = N3.frac (143679601284586033053) (8380614530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt7 : (1 : Int) * 8380614530000000000 < (143679601284586033053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135298986754586033052 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P00AtanShifted.lo = N3.frac (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ad8cd057d36ae03
  have hBridge24 : q11EdgeS001G031082P00AtanShifted.hi = N3.frac (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_deec264fb6e300b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (19175882702544309551434693906933190824398327683410223904030757393422020354059797306476809153541954139555693179581116304015981995093963625071402714533761 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P00AtanShifted.hi) = N3.frac (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (19175882702244963710826962427438776617147621242184127572774546307742934386932228018721006917382080396263904504248005396276624556355375352585224616013951 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P00AtanShifted.lo) = N3.frac (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P00AtanPositive.lo = N3.frac (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81a52f85be323f29
  have hBridge46 : q11EdgeS001G031082P00AtanPositive.hi = N3.frac (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_16fd0abae36cc4d3
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P00AtanShifted.hi) = q11EdgeS001G031082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P00AtanShifted.lo) = q11EdgeS001G031082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P00AtanValue_exact : atanI q11EdgeS001G031082P00AtanArgument = q11EdgeS001G031082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P00AtanArgument q11EdgeS001G031082P00AtanMagnitude q11EdgeS001G031082P00AtanPositive q11EdgeS001G031082P00AtanValue
    q11EdgeS001G031082P00AtanMagnitude_exact q11EdgeS001G031082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P00AtanArgument = N3.frac (143679601284586033053) (8380614530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt7 : (0 : Int) * 8380614530000000000 ≤ (143679601284586033053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143679601284586033053 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P00AtanPositive.lo = N3.frac (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81a52f85be323f29
  have hBridge10 : q11EdgeS001G031082P00AtanPositive.hi = N3.frac (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_16fd0abae36cc4d3
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1663048553669 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4000707478339470356046592203967407444937879627654864722897913883392122929474979037091471576141381895242502154549381603221187013303532953096872330847340711185150377984 rfl
  have hInt13 : (9495144841239499987052463778783079346587141809171927199613709277530785391297860968657240227980787330880583086845116565904580364090852450048883016776826744140678184259 : Int) * 1099511627776 < ((1663048553669 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2276933747061595271747338475319787923028441949860475700782922065104523051557893389619206477987858990511712314752572027507627900289035833136245569952659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P00AtanPositive.lo) = N3.frac (1663048553669) 1099511627776 := root129_rdn_cert (1663048553669 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1663048553671 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4000803570671955216771603894626087568655309715137667828962563430491085974138488935461618845218777493491739171995659289119465922817860377891870712289460923726810841087 rfl
  have hInt17 : (9495144841245209555882064636725392562895413572119336998689720448667551202591519384387497395800988347358538574347305565662242378796115198863655671409940993406316430013 : Int) * 1099511627776 ≤ (1663048553671 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2276837654729110411022326784661107799311011862377672594718272518005560006894383491249059208910463392262475297306294341609348990774708408341247188510539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS001G031082P00AtanPositive.hi) = N3.frac (1663048553671) 1099511627776 := root129_rup_cert (1663048553671 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P00AtanValue.lo = N3.frac (1663048553669) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082P00AtanValue.hi = N3.frac (1663048553671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663048553669 : Int) * 1099511627776 = (1663048553669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P00AtanPositive.lo) = q11EdgeS001G031082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663048553671 : Int) * 1099511627776 = (1663048553671 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P00AtanPositive.hi) = q11EdgeS001G031082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P00 : EV := ⟨⟨((-343055492781 : Rat) / 1099511627776), ((-171527746389 : Rat) / 549755813888)⟩, ⟨((842852691353 : Rat) / 1099511627776), ((421426345677 : Rat) / 549755813888)⟩, ⟨((1663048553669 : Rat) / 1099511627776), ((1663048553671 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082P00AtU_exact : edge q11EdgeS001G031082P00U q11EdgeS001G031082Y = q11EdgeS001G031082P00 := by
  refine q11Edge082_exact q11EdgeS001G031082P00U q11EdgeS001G031082Y q11EdgeS001G031082P00LogArgument q11EdgeS001G031082P00AtanArgument q11EdgeS001G031082P00LogValue q11EdgeS001G031082P00AtanValue q11EdgeS001G031082P00
    q11EdgeS001G031082P00LogArgument_exact q11EdgeS001G031082P00AtanArgument_exact q11EdgeS001G031082P00LogValue_exact q11EdgeS001G031082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P00U = N3.frac (431038803853758099159) (200602689021094205000) := rfl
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
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (431038803853758099159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431038803853758099159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P00LogValue.lo = N3.frac (842852691353) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G031082P00LogValue.hi = N3.frac (421426345677) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (842852691353 : Int) * (1099511627776 : Int) = (842852691353 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.lo) = N3.frac (842852691353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (421426345677 : Int) * (549755813888 : Int) = (421426345677 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.hi) = N3.frac (421426345677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P00AtanValue.lo = N3.frac (1663048553669) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082P00AtanValue.hi = N3.frac (1663048553671) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((842852691353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256658936423 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.lo) - (1 : Rat)) = N3.frac (-256658936423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (431038803853758099159 : Int) * (-256658936423 : Int) * (220564989141826013340190638080000 : Int) = (-110629960954147667361671110768257 : Int) * 200602689021094205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.lo) - (1 : Rat))) = N3.frac (-110629960954147667361671110768257) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1663048553669 : Int) * (344632795534103145844047872 : Int) = (65331416592065185362046875 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P00AtanValue.lo) = N3.frac (65331416592065185362046875) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-110629960954147667361671110768257 : Int) * 344632795534103145844047872 + (65331416592065185362046875 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (-68817854335225948729961110768257 : Int) * 220564989141826013340190638080000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P00AtanValue.lo)) = N3.frac (-68817854335225948729961110768257) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((421426345677 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128329468211 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.hi) - (1 : Rat)) = N3.frac (-128329468211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (431038803853758099159 : Int) * (-128329468211 : Int) * (110282494570913006670095319040000 : Int) = (-55314980476858314278908676334549 : Int) * 200602689021094205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.hi) - (1 : Rat))) = N3.frac (-55314980476858314278908676334549) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1663048553671 : Int) * (344632795534103145844047872 : Int) = (65331416592143753623265625 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P00AtanValue.hi) = N3.frac (65331416592143753623265625) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-55314980476858314278908676334549 : Int) * 344632795534103145844047872 + (65331416592143753623265625 : Int) * 110282494570913006670095319040000) * (110282494570913006670095319040000 : Int) = (-34408927167372313119463676334549 : Int) * 110282494570913006670095319040000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P00AtanValue.hi)) = N3.frac (-34408927167372313119463676334549) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-343055492781 : Int) * 220564989141826013340190638080000 ≤ (-68817854335225948729961110768257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109096039750318377033927720173568 rfl
  have hInt80 : (-68817854335225948729961110768257 : Int) * 1099511627776 < ((-343055492781 : Int)+1) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111468949391507636306262917906431 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P00AtanValue.lo))) = N3.frac (-343055492781) 1099511627776 := root129_rdn_cert (-343055492781 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110282494570913006670095319040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-343055492778 : Int)-1) * 110282494570913006670095319040000 < (-34408927167372313119463676334549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98592868534196441463241075326975 rfl
  have hInt84 : (-34408927167372313119463676334549 : Int) * 1099511627776 ≤ (-343055492778 : Int) * 110282494570913006670095319040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11689626036716565206854243713024 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P00AtanValue.hi))) = N3.frac (-343055492778) 1099511627776 := root129_rup_cert (-343055492778 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P00.g.lo = N3.frac (-343055492781) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-343055492781 : Int) * 1099511627776 = (-343055492781 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P00AtanValue.lo))) = q11EdgeS001G031082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P00.g.hi = N3.frac (-171527746389) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-343055492778 : Int) * 549755813888 = (-171527746389 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P00AtanValue.hi))) = q11EdgeS001G031082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P00.l.lo = N3.frac (842852691353) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842852691353 : Int) * 1099511627776 = (842852691353 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.lo) = q11EdgeS001G031082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P00.l.hi = N3.frac (421426345677) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (421426345677 : Int) * 549755813888 = (421426345677 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P00LogValue.hi) = q11EdgeS001G031082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P00.a.lo = N3.frac (1663048553669) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1663048553669 : Int) * 1099511627776 = (1663048553669 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082P00AtanValue.lo = q11EdgeS001G031082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P00.a.hi = N3.frac (1663048553671) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1663048553671 : Int) * 1099511627776 = (1663048553671 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082P00AtanValue.hi = q11EdgeS001G031082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P00_exact : edge (q11EdgeS001G031082X - pinnedEdge 0) q11EdgeS001G031082Y = q11EdgeS001G031082P00 := by
  rw [q11EdgeS001G031082P00U_exact]
  exact q11EdgeS001G031082P00AtU_exact

end Li2Lean.P0.Q11Data
end
