/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G019.Coordinates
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
def q11EdgeS001G019082P01U : Rat := ((317235105950006949047 : Rat) / 156575864527785702500)
def q11EdgeS001G019082P01LogArgument : Rat := ((100905122786199791003361655607589254208209 : Rat) / 24516001352623501030126667763418506250000)
def q11EdgeS001G019082P01AtanArgument : Rat := ((45319300850000992721 : Rat) / 2334350143750000000)
theorem q11EdgeS001G019082P01U_exact : q11EdgeS001G019082X - pinnedEdge 1 = q11EdgeS001G019082P01U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (12 : Int) * 313151729055571405000) * (156575864527785702500 : Int) = (317235105950006949047 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 1) = N3.frac (317235105950006949047) (156575864527785702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P01U = N3.frac (317235105950006949047) (156575864527785702500) := rfl
  have hInt9 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317235105950006949047 : Int) * 156575864527785702500 = (317235105950006949047 : Int) * 156575864527785702500 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 1) = q11EdgeS001G019082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P01LogArgument_exact : q11EdgeS001G019082P01U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P01LogArgument := by
  have hBridge1 : q11EdgeS001G019082P01U = N3.frac (317235105950006949047) (156575864527785702500) := rfl
  have hInt2 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317235105950006949047 : Int) * (317235105950006949047 : Int) * (24516001352623501030126667763418506250000 : Int) = (100638112447112134365822593107589254208209 : Int) * 156575864527785702500 * 156575864527785702500 := rfl
  have hBridge6 : (q11EdgeS001G019082P01U * q11EdgeS001G019082P01U) = N3.frac (100638112447112134365822593107589254208209) (24516001352623501030126667763418506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01U ^ 2) = (q11EdgeS001G019082P01U * q11EdgeS001G019082P01U) := pow_two q11EdgeS001G019082P01U
  have hBridge8 : (q11EdgeS001G019082P01U ^ 2) = N3.frac (100638112447112134365822593107589254208209) (24516001352623501030126667763418506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100638112447112134365822593107589254208209 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 24516001352623501030126667763418506250000) * (24516001352623501030126667763418506250000 : Int) = (100905122786199791003361655607589254208209 : Int) * 24516001352623501030126667763418506250000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P01U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (100905122786199791003361655607589254208209) (24516001352623501030126667763418506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P01LogArgument = N3.frac (100905122786199791003361655607589254208209) (24516001352623501030126667763418506250000) := rfl
  have hInt23 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100905122786199791003361655607589254208209 : Int) * 24516001352623501030126667763418506250000 = (100905122786199791003361655607589254208209 : Int) * 24516001352623501030126667763418506250000 := rfl
  have hBridge26 : ((q11EdgeS001G019082P01U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P01AtanArgument_exact : q11EdgeS001G019082P01U / q11EdgeS001G019082Y = q11EdgeS001G019082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P01U = N3.frac (317235105950006949047) (156575864527785702500) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2334350143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317235105950006949047 : Int) * 62630345811114281 * (2334350143750000000 : Int) = (45319300850000992721 : Int) * 156575864527785702500 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P01U / q11EdgeS001G019082Y) = N3.frac (45319300850000992721) (2334350143750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P01AtanArgument = N3.frac (45319300850000992721) (2334350143750000000) := rfl
  have hInt10 : (2334350143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2334350143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45319300850000992721 : Int) * 2334350143750000000 = (45319300850000992721 : Int) * 2334350143750000000 := rfl
  have hBridge13 : (q11EdgeS001G019082P01U / q11EdgeS001G019082Y) = q11EdgeS001G019082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P01LogK : Int := 2
def q11EdgeS001G019082P01LogDown : Rat := ((70710422329 : Rat) / 68719476736)
def q11EdgeS001G019082P01LogUp : Rat := ((1131366757265 : Rat) / 1099511627776)
def q11EdgeS001G019082P01LogY : Rat := ((1990945593 : Rat) / 139429899065)
theorem q11EdgeS001G019082P01LogK_exact : logRed q11EdgeS001G019082P01LogArgument = q11EdgeS001G019082P01LogK := by
  have hBridge1 : q11EdgeS001G019082P01LogArgument = N3.frac (100905122786199791003361655607589254208209) (24516001352623501030126667763418506250000) := rfl
  have hInt2 : (24516001352623501030126667763418506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (510070927785710046995456334460791316689 : Int) * 100905122786199791003361655607589254208209 + (-2099394956689384997900603264886476649962 : Int) * 24516001352623501030126667763418506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P01LogArgument.num = (100905122786199791003361655607589254208209 : Int) ∧ q11EdgeS001G019082P01LogArgument.den = (24516001352623501030126667763418506250000 : Nat) := N3.canonical hInt2 (510070927785710046995456334460791316689) (-2099394956689384997900603264886476649962) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100905122786199791003361655607589254208209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100905122786199791003361655607589254208209 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100905122786199791003361655607589254208209 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24516001352623501030126667763418506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24516001352623501030126667763418506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24516001352623501030126667763418506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100905122786199791003361655607589254208209 : Int) * 1 * (98064005410494004120506671053674025000000 : Int) = (100905122786199791003361655607589254208209 : Int) * 24516001352623501030126667763418506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P01LogArgument / pow2z (2 : Int)) = N3.frac (100905122786199791003361655607589254208209) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100905122786199791003361655607589254208209 : Int) * 3 ≤ (4 : Int) * 98064005410494004120506671053674025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89540653283376643471941717391928337375373 rfl
  have hBridge42 : (q11EdgeS001G019082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt45 : (2 : Int) * 98064005410494004120506671053674025000000 ≤ (100905122786199791003361655607589254208209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106587357537611364769071624715419712624627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G019082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100905122786199791003361655607589254208209 : Int) - (Nat.log2 24516001352623501030126667763418506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G019082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G019082P01LogDown_exact : rdn (q11EdgeS001G019082P01LogArgument / pow2z q11EdgeS001G019082P01LogK) = q11EdgeS001G019082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogArgument = N3.frac (100905122786199791003361655607589254208209) (24516001352623501030126667763418506250000) := rfl
  have hInt10 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100905122786199791003361655607589254208209 : Int) * 1 * (98064005410494004120506671053674025000000 : Int) = (100905122786199791003361655607589254208209 : Int) * 24516001352623501030126667763418506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P01LogArgument / pow2z q11EdgeS001G019082P01LogK) = N3.frac (100905122786199791003361655607589254208209) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98064005410494004120506671053674025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131366757264 : Int) * 98064005410494004120506671053674025000000 ≤ (100905122786199791003361655607589254208209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1727997124487530448063436116868011613184 rfl
  have hInt18 : (100905122786199791003361655607589254208209 : Int) * 1099511627776 < ((1131366757264 : Int)+1) * 98064005410494004120506671053674025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96336008286006473672443234936806013386815 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P01LogArgument / pow2z q11EdgeS001G019082P01LogK)) = N3.frac (1131366757264) 1099511627776 := root129_rdn_cert (1131366757264 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P01LogDown = N3.frac (70710422329) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131366757264 : Int) * 68719476736 = (70710422329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P01LogArgument / pow2z q11EdgeS001G019082P01LogK)) = q11EdgeS001G019082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P01LogUp_exact : rup (q11EdgeS001G019082P01LogArgument / pow2z q11EdgeS001G019082P01LogK) = q11EdgeS001G019082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogArgument = N3.frac (100905122786199791003361655607589254208209) (24516001352623501030126667763418506250000) := rfl
  have hInt10 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100905122786199791003361655607589254208209 : Int) * 1 * (98064005410494004120506671053674025000000 : Int) = (100905122786199791003361655607589254208209 : Int) * 24516001352623501030126667763418506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P01LogArgument / pow2z q11EdgeS001G019082P01LogK) = N3.frac (100905122786199791003361655607589254208209) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98064005410494004120506671053674025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131366757265 : Int)-1) * 98064005410494004120506671053674025000000 < (100905122786199791003361655607589254208209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1727997124487530448063436116868011613183 rfl
  have hInt18 : (100905122786199791003361655607589254208209 : Int) * 1099511627776 ≤ (1131366757265 : Int) * 98064005410494004120506671053674025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96336008286006473672443234936806013386816 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P01LogArgument / pow2z q11EdgeS001G019082P01LogK)) = N3.frac (1131366757265) 1099511627776 := root129_rup_cert (1131366757265 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P01LogUp = N3.frac (1131366757265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131366757265 : Int) * 1099511627776 = (1131366757265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P01LogArgument / pow2z q11EdgeS001G019082P01LogK)) = q11EdgeS001G019082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P01LogY_exact : logCoordinate q11EdgeS001G019082P01LogDown = q11EdgeS001G019082P01LogY := by
  have hBridge1 : q11EdgeS001G019082P01LogDown = N3.frac (70710422329) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((70710422329 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (1990945593 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P01LogDown - (1 : Rat)) = N3.frac (1990945593) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((70710422329 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139429899065 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P01LogDown + (1 : Rat)) = N3.frac (139429899065) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1990945593 : Int) * 68719476736 * (139429899065 : Int) = (1990945593 : Int) * 68719476736 * (139429899065 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P01LogDown - (1 : Rat)) / (q11EdgeS001G019082P01LogDown + (1 : Rat))) = N3.frac (1990945593) (139429899065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P01LogDown = ((q11EdgeS001G019082P01LogDown - (1 : Rat)) / (q11EdgeS001G019082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P01LogDown = N3.frac (1990945593) (139429899065) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt23 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1990945593 : Int) * 139429899065 = (1990945593 : Int) * 139429899065 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P01LogDown = q11EdgeS001G019082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P01LogH0 : Rat := ((30547898181032840346599203562045099086125892719655078247801769603564255110061815237317984758297741650533555059524 : Rat) / 30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875)
def q11EdgeS001G019082P01LogH1 : Rat := ((1571423066669858017755120809978000654076883920922345210198767835952004228259360233024377003 : Rat) / 4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625)
def q11EdgeS001G019082P01LogH2 : Rat := ((16166701309232681513945819720533909190940220116637181536839344456224 : Rat) / 80821733849222288852177897220451693003936589227245990825247926546875)
def q11EdgeS001G019082P01LogH3 : Rat := ((4158006996315219709292475833791881381180763607 : Rat) / 29101433149468635670257118290880094115289998125)
def q11EdgeS001G019082P01LogH4 : Rat := ((213883339065225541711316 : Rat) / 1924628978574332699548275)
def q11EdgeS001G019082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P01LogP1 : Rat := ((3963864354286121649 : Rat) / 19440696753276087874225)
def q11EdgeS001G019082P01LogP2 : Rat := ((15712220619180132126839465090026479201 : Rat) / 377940690252839424289053484297144079419350625)
def q11EdgeS001G019082P01LogP3 : Rat := ((62281111239047540915600782782952546730802610836654322449 : Rat) / 7347430349929298986561627020041063000357871747931453711386175140625)
def q11EdgeS001G019082P01LogP4 : Rat := ((246873876785789294595975180964009184655296894664914987481701887328085598401 : Rat) / 142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625)
def q11EdgeS001G019082P01LogP5 : Rat := ((978574560195614239324763704428282571524230855613868337405179117097401707891207353381645883249 : Rat) / 2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625)
def q11EdgeS001G019082P01LogP6 : Rat := ((3878936817170613917226874786179743272350722947437206866554555273214840806052950008369436035012039052595265357601 : Rat) / 53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625)
theorem q11EdgeS001G019082P01LogH6_exact : hsum (q11EdgeS001G019082P01LogY ^ 2) 6 0 = q11EdgeS001G019082P01LogH6 := by
  have hBridge1 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt2 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge6 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge8 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P01LogH5_exact : hsum (q11EdgeS001G019082P01LogY ^ 2) 5 1 = q11EdgeS001G019082P01LogH5 := by
  have hBridge1 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt2 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge6 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge8 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3963864354286121649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19440696753276087874225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH6)) = q11EdgeS001G019082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 5 0 q11EdgeS001G019082P01LogH6 q11EdgeS001G019082P01LogH5 q11EdgeS001G019082P01LogH6_exact hBridge32
theorem q11EdgeS001G019082P01LogH4_exact : hsum (q11EdgeS001G019082P01LogY ^ 2) 4 2 = q11EdgeS001G019082P01LogH4 := by
  have hBridge1 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt2 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge6 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge8 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogH4 = N3.frac (213883339065225541711316) (1924628978574332699548275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213847664286036966616475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3963864354286121649 : Int) * (1 : Int) * (213847664286036966616475 : Int) = (3963864354286121649 : Int) * 19440696753276087874225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH5) = N3.frac (3963864354286121649) (213847664286036966616475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213847664286036966616475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1924628978574332699548275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213847664286036966616475 + (3963864354286121649 : Int) * 9) * (1924628978574332699548275 : Int) = (213883339065225541711316 : Int) * 9 * 213847664286036966616475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH5)) = N3.frac (213883339065225541711316) (1924628978574332699548275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1924628978574332699548275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1924628978574332699548275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213883339065225541711316 : Int) * 1924628978574332699548275 = (213883339065225541711316 : Int) * 1924628978574332699548275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH5)) = q11EdgeS001G019082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 4 1 q11EdgeS001G019082P01LogH5 q11EdgeS001G019082P01LogH4 q11EdgeS001G019082P01LogH5_exact hBridge32
theorem q11EdgeS001G019082P01LogH3_exact : hsum (q11EdgeS001G019082P01LogY ^ 2) 3 3 = q11EdgeS001G019082P01LogH3 := by
  have hBridge1 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt2 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge6 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge8 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogH3 = N3.frac (4158006996315219709292475833791881381180763607) (29101433149468635670257118290880094115289998125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P01LogH4 = N3.frac (213883339065225541711316) (1924628978574332699548275) := rfl
  have hInt19 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1924628978574332699548275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4157347592781233667179588327268584873612856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3963864354286121649 : Int) * (213883339065225541711316 : Int) * (4157347592781233667179588327268584873612856875 : Int) = (94200504855148873269643789042358223986676 : Int) * 19440696753276087874225 * 1924628978574332699548275 := rfl
  have hBridge23 : ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH4) = N3.frac (94200504855148873269643789042358223986676) (4157347592781233667179588327268584873612856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4157347592781233667179588327268584873612856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29101433149468635670257118290880094115289998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4157347592781233667179588327268584873612856875 + (94200504855148873269643789042358223986676 : Int) * 7) * (29101433149468635670257118290880094115289998125 : Int) = (4158006996315219709292475833791881381180763607 : Int) * 7 * 4157347592781233667179588327268584873612856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH4)) = N3.frac (4158006996315219709292475833791881381180763607) (29101433149468635670257118290880094115289998125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29101433149468635670257118290880094115289998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29101433149468635670257118290880094115289998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4158006996315219709292475833791881381180763607 : Int) * 29101433149468635670257118290880094115289998125 = (4158006996315219709292475833791881381180763607 : Int) * 29101433149468635670257118290880094115289998125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH4)) = q11EdgeS001G019082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 3 2 q11EdgeS001G019082P01LogH4 q11EdgeS001G019082P01LogH3 q11EdgeS001G019082P01LogH4_exact hBridge32
theorem q11EdgeS001G019082P01LogH2_exact : hsum (q11EdgeS001G019082P01LogY ^ 2) 2 4 = q11EdgeS001G019082P01LogH2 := by
  have hBridge1 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt2 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge6 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge8 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogH2 = N3.frac (16166701309232681513945819720533909190940220116637181536839344456224) (80821733849222288852177897220451693003936589227245990825247926546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P01LogH3 = N3.frac (4158006996315219709292475833791881381180763607) (29101433149468635670257118290880094115289998125) := rfl
  have hInt19 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29101433149468635670257118290880094115289998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80821733849222288852177897220451693003936589227245990825247926546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3963864354286121649 : Int) * (4158006996315219709292475833791881381180763607 : Int) * (80821733849222288852177897220451693003936589227245990825247926546875 : Int) = (2354539388223743510240276443570590152902271187983371789759146849 : Int) * 19440696753276087874225 * 29101433149468635670257118290880094115289998125 := rfl
  have hBridge23 : ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH3) = N3.frac (2354539388223743510240276443570590152902271187983371789759146849) (80821733849222288852177897220451693003936589227245990825247926546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80821733849222288852177897220451693003936589227245990825247926546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80821733849222288852177897220451693003936589227245990825247926546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80821733849222288852177897220451693003936589227245990825247926546875 + (2354539388223743510240276443570590152902271187983371789759146849 : Int) * 5) * (80821733849222288852177897220451693003936589227245990825247926546875 : Int) = (16166701309232681513945819720533909190940220116637181536839344456224 : Int) * 5 * 80821733849222288852177897220451693003936589227245990825247926546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH3)) = N3.frac (16166701309232681513945819720533909190940220116637181536839344456224) (80821733849222288852177897220451693003936589227245990825247926546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80821733849222288852177897220451693003936589227245990825247926546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80821733849222288852177897220451693003936589227245990825247926546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16166701309232681513945819720533909190940220116637181536839344456224 : Int) * 80821733849222288852177897220451693003936589227245990825247926546875 = (16166701309232681513945819720533909190940220116637181536839344456224 : Int) * 80821733849222288852177897220451693003936589227245990825247926546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH3)) = q11EdgeS001G019082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 2 3 q11EdgeS001G019082P01LogH3 q11EdgeS001G019082P01LogH2 q11EdgeS001G019082P01LogH3_exact hBridge32
theorem q11EdgeS001G019082P01LogH1_exact : hsum (q11EdgeS001G019082P01LogY ^ 2) 1 5 = q11EdgeS001G019082P01LogH1 := by
  have hBridge1 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt2 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge6 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge8 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogH1 = N3.frac (1571423066669858017755120809978000654076883920922345210198767835952004228259360233024377003) (4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P01LogH2 = N3.frac (16166701309232681513945819720533909190940220116637181536839344456224) (80821733849222288852177897220451693003936589227245990825247926546875) := rfl
  have hInt19 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80821733849222288852177897220451693003936589227245990825247926546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1571230818836719843153373451870689664280107910523775070445112537097911868295790663566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3963864354286121649 : Int) * (16166701309232681513945819720533909190940220116637181536839344456224 : Int) * (1571230818836719843153373451870689664280107910523775070445112537097911868295790663566796875 : Int) = (64082611046058200582452702436996598925336799523379917885099618030786654523189819193376 : Int) * 19440696753276087874225 * 80821733849222288852177897220451693003936589227245990825247926546875 := rfl
  have hBridge23 : ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH2) = N3.frac (64082611046058200582452702436996598925336799523379917885099618030786654523189819193376) (1571230818836719843153373451870689664280107910523775070445112537097911868295790663566796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1571230818836719843153373451870689664280107910523775070445112537097911868295790663566796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1571230818836719843153373451870689664280107910523775070445112537097911868295790663566796875 + (64082611046058200582452702436996598925336799523379917885099618030786654523189819193376 : Int) * 3) * (4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625 : Int) = (1571423066669858017755120809978000654076883920922345210198767835952004228259360233024377003 : Int) * 3 * 1571230818836719843153373451870689664280107910523775070445112537097911868295790663566796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH2)) = N3.frac (1571423066669858017755120809978000654076883920922345210198767835952004228259360233024377003) (4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1571423066669858017755120809978000654076883920922345210198767835952004228259360233024377003 : Int) * 4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625 = (1571423066669858017755120809978000654076883920922345210198767835952004228259360233024377003 : Int) * 4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH2)) = q11EdgeS001G019082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 1 4 q11EdgeS001G019082P01LogH2 q11EdgeS001G019082P01LogH1 q11EdgeS001G019082P01LogH2_exact hBridge32
theorem q11EdgeS001G019082P01LogH0_exact : hsum (q11EdgeS001G019082P01LogY ^ 2) 0 6 = q11EdgeS001G019082P01LogH0 := by
  have hBridge1 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt2 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge6 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge8 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P01LogH0 = N3.frac (30547898181032840346599203562045099086125892719655078247801769603564255110061815237317984758297741650533555059524) (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P01LogH1 = N3.frac (1571423066669858017755120809978000654076883920922345210198767835952004228259360233024377003) (4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625) := rfl
  have hInt19 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3963864354286121649 : Int) * (1571423066669858017755120809978000654076883920922345210198767835952004228259360233024377003 : Int) * (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 : Int) = (2076302626491877947310946398090456920409722050135798527008473364047064095415102143058334054935670022432012649 : Int) * 19440696753276087874225 * 4713692456510159529460120355612068992840323731571325211335337611293735604887371990700390625 := rfl
  have hBridge23 : ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH1) = N3.frac (2076302626491877947310946398090456920409722050135798527008473364047064095415102143058334054935670022432012649) (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 + (2076302626491877947310946398090456920409722050135798527008473364047064095415102143058334054935670022432012649 : Int) * 1) * (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 : Int) = (30547898181032840346599203562045099086125892719655078247801769603564255110061815237317984758297741650533555059524 : Int) * 1 * 30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH1)) = N3.frac (30547898181032840346599203562045099086125892719655078247801769603564255110061815237317984758297741650533555059524) (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30547898181032840346599203562045099086125892719655078247801769603564255110061815237317984758297741650533555059524 : Int) * 30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 = (30547898181032840346599203562045099086125892719655078247801769603564255110061815237317984758297741650533555059524 : Int) * 30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P01LogY ^ 2) * q11EdgeS001G019082P01LogH1)) = q11EdgeS001G019082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 0 5 q11EdgeS001G019082P01LogH1 q11EdgeS001G019082P01LogH0 q11EdgeS001G019082P01LogH1_exact hBridge32
theorem q11EdgeS001G019082P01LogP0_exact : (q11EdgeS001G019082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P01LogP0 := by
  have hBridge1 : q11EdgeS001G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P01LogP1_exact : (q11EdgeS001G019082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P01LogP1 := by
  have hBridge1 : q11EdgeS001G019082P01LogP1 = N3.frac (3963864354286121649) (19440696753276087874225) := rfl
  have hBridge2 : q11EdgeS001G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt4 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge8 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge10 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3963864354286121649 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 1 * 19440696753276087874225 := rfl
  have hBridge15 : (q11EdgeS001G019082P01LogP0 * (q11EdgeS001G019082P01LogY ^ 2)) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3963864354286121649 : Int) * 19440696753276087874225 = (3963864354286121649 : Int) * 19440696753276087874225 := rfl
  have hBridge19 : (q11EdgeS001G019082P01LogP0 * (q11EdgeS001G019082P01LogY ^ 2)) = q11EdgeS001G019082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 0 q11EdgeS001G019082P01LogP0 q11EdgeS001G019082P01LogP1 q11EdgeS001G019082P01LogP0_exact hBridge19
theorem q11EdgeS001G019082P01LogP2_exact : (q11EdgeS001G019082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P01LogP2 := by
  have hBridge1 : q11EdgeS001G019082P01LogP2 = N3.frac (15712220619180132126839465090026479201) (377940690252839424289053484297144079419350625) := rfl
  have hBridge2 : q11EdgeS001G019082P01LogP1 = N3.frac (3963864354286121649) (19440696753276087874225) := rfl
  have hBridge3 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt4 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge8 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge10 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge9.trans hBridge8
  have hInt11 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (377940690252839424289053484297144079419350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3963864354286121649 : Int) * (3963864354286121649 : Int) * (377940690252839424289053484297144079419350625 : Int) = (15712220619180132126839465090026479201 : Int) * 19440696753276087874225 * 19440696753276087874225 := rfl
  have hBridge15 : (q11EdgeS001G019082P01LogP1 * (q11EdgeS001G019082P01LogY ^ 2)) = N3.frac (15712220619180132126839465090026479201) (377940690252839424289053484297144079419350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (377940690252839424289053484297144079419350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (377940690252839424289053484297144079419350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15712220619180132126839465090026479201 : Int) * 377940690252839424289053484297144079419350625 = (15712220619180132126839465090026479201 : Int) * 377940690252839424289053484297144079419350625 := rfl
  have hBridge19 : (q11EdgeS001G019082P01LogP1 * (q11EdgeS001G019082P01LogY ^ 2)) = q11EdgeS001G019082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 1 q11EdgeS001G019082P01LogP1 q11EdgeS001G019082P01LogP2 q11EdgeS001G019082P01LogP1_exact hBridge19
theorem q11EdgeS001G019082P01LogP3_exact : (q11EdgeS001G019082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P01LogP3 := by
  have hBridge1 : q11EdgeS001G019082P01LogP3 = N3.frac (62281111239047540915600782782952546730802610836654322449) (7347430349929298986561627020041063000357871747931453711386175140625) := rfl
  have hBridge2 : q11EdgeS001G019082P01LogP2 = N3.frac (15712220619180132126839465090026479201) (377940690252839424289053484297144079419350625) := rfl
  have hBridge3 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt4 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge8 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge10 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge9.trans hBridge8
  have hInt11 : (377940690252839424289053484297144079419350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7347430349929298986561627020041063000357871747931453711386175140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15712220619180132126839465090026479201 : Int) * (3963864354286121649 : Int) * (7347430349929298986561627020041063000357871747931453711386175140625 : Int) = (62281111239047540915600782782952546730802610836654322449 : Int) * 377940690252839424289053484297144079419350625 * 19440696753276087874225 := rfl
  have hBridge15 : (q11EdgeS001G019082P01LogP2 * (q11EdgeS001G019082P01LogY ^ 2)) = N3.frac (62281111239047540915600782782952546730802610836654322449) (7347430349929298986561627020041063000357871747931453711386175140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7347430349929298986561627020041063000357871747931453711386175140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7347430349929298986561627020041063000357871747931453711386175140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62281111239047540915600782782952546730802610836654322449 : Int) * 7347430349929298986561627020041063000357871747931453711386175140625 = (62281111239047540915600782782952546730802610836654322449 : Int) * 7347430349929298986561627020041063000357871747931453711386175140625 := rfl
  have hBridge19 : (q11EdgeS001G019082P01LogP2 * (q11EdgeS001G019082P01LogY ^ 2)) = q11EdgeS001G019082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 2 q11EdgeS001G019082P01LogP2 q11EdgeS001G019082P01LogP3 q11EdgeS001G019082P01LogP2_exact hBridge19
theorem q11EdgeS001G019082P01LogP4_exact : (q11EdgeS001G019082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P01LogP4 := by
  have hBridge1 : q11EdgeS001G019082P01LogP4 = N3.frac (246873876785789294595975180964009184655296894664914987481701887328085598401) (142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625) := rfl
  have hBridge2 : q11EdgeS001G019082P01LogP3 = N3.frac (62281111239047540915600782782952546730802610836654322449) (7347430349929298986561627020041063000357871747931453711386175140625) := rfl
  have hBridge3 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt4 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge8 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge10 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge9.trans hBridge8
  have hInt11 : (7347430349929298986561627020041063000357871747931453711386175140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62281111239047540915600782782952546730802610836654322449 : Int) * (3963864354286121649 : Int) * (142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625 : Int) = (246873876785789294595975180964009184655296894664914987481701887328085598401 : Int) * 7347430349929298986561627020041063000357871747931453711386175140625 * 19440696753276087874225 := rfl
  have hBridge15 : (q11EdgeS001G019082P01LogP3 * (q11EdgeS001G019082P01LogY ^ 2)) = N3.frac (246873876785789294595975180964009184655296894664914987481701887328085598401) (142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246873876785789294595975180964009184655296894664914987481701887328085598401 : Int) * 142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625 = (246873876785789294595975180964009184655296894664914987481701887328085598401 : Int) * 142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625 := rfl
  have hBridge19 : (q11EdgeS001G019082P01LogP3 * (q11EdgeS001G019082P01LogY ^ 2)) = q11EdgeS001G019082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 3 q11EdgeS001G019082P01LogP3 q11EdgeS001G019082P01LogP4 q11EdgeS001G019082P01LogP3_exact hBridge19
theorem q11EdgeS001G019082P01LogP5_exact : (q11EdgeS001G019082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P01LogP5 := by
  have hBridge1 : q11EdgeS001G019082P01LogP5 = N3.frac (978574560195614239324763704428282571524230855613868337405179117097401707891207353381645883249) (2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625) := rfl
  have hBridge2 : q11EdgeS001G019082P01LogP4 = N3.frac (246873876785789294595975180964009184655296894664914987481701887328085598401) (142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625) := rfl
  have hBridge3 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt4 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge8 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge10 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge9.trans hBridge8
  have hInt11 : (142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246873876785789294595975180964009184655296894664914987481701887328085598401 : Int) * (3963864354286121649 : Int) * (2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625 : Int) = (978574560195614239324763704428282571524230855613868337405179117097401707891207353381645883249 : Int) * 142839165348792713013943041079153605843646173683979551858646594281628351663253696687890625 * 19440696753276087874225 := rfl
  have hBridge15 : (q11EdgeS001G019082P01LogP4 * (q11EdgeS001G019082P01LogY ^ 2)) = N3.frac (978574560195614239324763704428282571524230855613868337405179117097401707891207353381645883249) (2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (978574560195614239324763704428282571524230855613868337405179117097401707891207353381645883249 : Int) * 2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625 = (978574560195614239324763704428282571524230855613868337405179117097401707891207353381645883249 : Int) * 2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625 := rfl
  have hBridge19 : (q11EdgeS001G019082P01LogP4 * (q11EdgeS001G019082P01LogY ^ 2)) = q11EdgeS001G019082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 4 q11EdgeS001G019082P01LogP4 q11EdgeS001G019082P01LogP5 q11EdgeS001G019082P01LogP4_exact hBridge19
theorem q11EdgeS001G019082P01LogP6_exact : (q11EdgeS001G019082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P01LogP6 := by
  have hBridge1 : q11EdgeS001G019082P01LogP6 = N3.frac (3878936817170613917226874786179743272350722947437206866554555273214840806052950008369436035012039052595265357601) (53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625) := rfl
  have hBridge2 : q11EdgeS001G019082P01LogP5 = N3.frac (978574560195614239324763704428282571524230855613868337405179117097401707891207353381645883249) (2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625) := rfl
  have hBridge3 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hInt4 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge8 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge10 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge9.trans hBridge8
  have hInt11 : (2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (978574560195614239324763704428282571524230855613868337405179117097401707891207353381645883249 : Int) * (3963864354286121649 : Int) * (53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625 : Int) = (3878936817170613917226874786179743272350722947437206866554555273214840806052950008369436035012039052595265357601 : Int) * 2776892898036940769877444783240637148109589363418631131752251011836382549633309103197720584022073270955556640625 * 19440696753276087874225 := rfl
  have hBridge15 : (q11EdgeS001G019082P01LogP5 * (q11EdgeS001G019082P01LogY ^ 2)) = N3.frac (3878936817170613917226874786179743272350722947437206866554555273214840806052950008369436035012039052595265357601) (53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3878936817170613917226874786179743272350722947437206866554555273214840806052950008369436035012039052595265357601 : Int) * 53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625 = (3878936817170613917226874786179743272350722947437206866554555273214840806052950008369436035012039052595265357601 : Int) * 53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625 := rfl
  have hBridge19 : (q11EdgeS001G019082P01LogP5 * (q11EdgeS001G019082P01LogY ^ 2)) = q11EdgeS001G019082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01LogY ^ 2) 5 q11EdgeS001G019082P01LogP5 q11EdgeS001G019082P01LogP6 q11EdgeS001G019082P01LogP5_exact hBridge19
def q11EdgeS001G019082P01LogPositive : QI := ⟨((388912292023 : Rat) / 274877906944), ((777824584047 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P01LogPositive_exact : logPos q11EdgeS001G019082P01LogArgument q11EdgeS001G019082P01LogK = q11EdgeS001G019082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P01LogArgument q11EdgeS001G019082P01LogK q11EdgeS001G019082P01LogDown q11EdgeS001G019082P01LogUp q11EdgeS001G019082P01LogY q11EdgeS001G019082P01LogH0 q11EdgeS001G019082P01LogP6 q11EdgeS001G019082P01LogPositive
    q11EdgeS001G019082P01LogDown_exact q11EdgeS001G019082P01LogUp_exact q11EdgeS001G019082P01LogY_exact q11EdgeS001G019082P01LogH0_exact q11EdgeS001G019082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P01LogDown = N3.frac (70710422329) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G019082P01LogUp = N3.frac (1131366757265) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P01LogY = N3.frac (1990945593) (139429899065) := rfl
  have hBridge7 : q11EdgeS001G019082P01LogH0 = N3.frac (30547898181032840346599203562045099086125892719655078247801769603564255110061815237317984758297741650533555059524) (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875) := rfl
  have hBridge8 : q11EdgeS001G019082P01LogP6 = N3.frac (3878936817170613917226874786179743272350722947437206866554555273214840806052950008369436035012039052595265357601) (53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (70710422329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70710422328 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (139429899065 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139429899064 rfl
  have hInt15 : (0 : Int) * 139429899065 ≤ (1990945593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1990945593 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G019082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1990945593 : Int) * (30547898181032840346599203562045099086125892719655078247801769603564255110061815237317984758297741650533555059524 : Int) * (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 : Int) = (60819203258940049676334276869163592092770673553388062517531095129817610803705301004318490894174058920982327544382160477732 : Int) * 139429899065 * 30545821878406348468651892615647008629205482997604942449274761130200208045966400135174926424242805980511123046875 := rfl
  have hBridge21 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0) = N3.frac (60819203258940049676334276869163592092770673553388062517531095129817610803705301004318490894174058920982327544382160477732) (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (60819203258940049676334276869163592092770673553388062517531095129817610803705301004318490894174058920982327544382160477732 : Int) * (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 : Int) = (121638406517880099352668553738327184185541347106776125035062190259635221607410602008636981788348117841964655088764320955464 : Int) * 1 * 4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) = N3.frac (121638406517880099352668553738327184185541347106776125035062190259635221607410602008636981788348117841964655088764320955464) (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7527085837973880065998842150781759969931274672361085584492402759353647528307853347443015360695285998080932211826045653608494630703761783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1990945593 : Int) * (3878936817170613917226874786179743272350722947437206866554555273214840806052950008369436035012039052595265357601 : Int) * (7527085837973880065998842150781759969931274672361085584492402759353647528307853347443015360695285998080932211826045653608494630703761783447265625 : Int) = (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393 : Int) * 139429899065 * 53984732747062180956179279658160742066884997442432062227444622294173411681138645794823414338353383344901958900561337457986738525390625 := rfl
  have hBridge31 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) = N3.frac (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393) (7527085837973880065998842150781759969931274672361085584492402759353647528307853347443015360695285998080932211826045653608494630703761783447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (139429899065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1990945593 : Int) * (1990945593 : Int) * (19440696753276087874225 : Int) = (3963864354286121649 : Int) * 139429899065 * 139429899065 := rfl
  have hBridge36 : (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) = N3.frac (3963864354286121649) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G019082P01LogY ^ 2) = (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogY) := pow_two q11EdgeS001G019082P01LogY
  have hBridge38 : (q11EdgeS001G019082P01LogY ^ 2) = N3.frac (3963864354286121649) (19440696753276087874225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19440696753276087874225 - (3963864354286121649 : Int) * 1) * (19440696753276087874225 : Int) = (19436732888921801752576 : Int) * 1 * 19440696753276087874225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2)) = N3.frac (19436732888921801752576) (19440696753276087874225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7527085837973880065998842150781759969931274672361085584492402759353647528307853347443015360695285998080932211826045653608494630703761783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19440696753276087874225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7525551101455767945696791135208996892259627368188903664952320167362883149446438988060540570109000398934353972305334998632562640184934400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19436732888921801752576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393 : Int) * 19440696753276087874225 * (7525551101455767945696791135208996892259627368188903664952320167362883149446438988060540570109000398934353972305334998632562640184934400000000000 : Int) = (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393 : Int) * 7527085837973880065998842150781759969931274672361085584492402759353647528307853347443015360695285998080932211826045653608494630703761783447265625 * (19436732888921801752576 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))) = N3.frac (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393) (7525551101455767945696791135208996892259627368188903664952320167362883149446438988060540570109000398934353972305334998632562640184934400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7525551101455767945696791135208996892259627368188903664952320167362883149446438988060540570109000398934353972305334998632562640184934400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393 : Int) * (3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000 : Int) = (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393 : Int) * 1 * 7525551101455767945696791135208996892259627368188903664952320167362883149446438988060540570109000398934353972305334998632562640184934400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2)))) = N3.frac (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393) (3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G019082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G019082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G019082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G019082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1131366757265 : Int) * 68719476736 - (70710422329 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS001G019082P01LogUp - q11EdgeS001G019082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131366757264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70710422329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1131366757264 : Int) = (1 : Int) * 1099511627776 * (70710422329 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G019082P01LogUp - q11EdgeS001G019082P01LogDown) / q11EdgeS001G019082P01LogDown) = N3.frac (1) (1131366757264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (41390531058006723701332351243649482907427950525038970157237760920495857321955414434332973135599502194138946847679342492479094521017139200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((121638406517880099352668553738327184185541347106776125035062190259635221607410602008636981788348117841964655088764320955464 : Int) * 3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000 - (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393 : Int) * 4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875) * (41390531058006723701332351243649482907427950525038970157237760920495857321955414434332973135599502194138946847679342492479094521017139200000000000 : Int) = (1182126608261060091718642152762552717365405434694913379873352264027051598710998230724593158389028771902658207050350186486571717174958444941611309 : Int) * 4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 * 3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) = N3.frac (1182126608261060091718642152762552717365405434694913379873352264027051598710998230724593158389028771902658207050350186486571717174958444941611309) (41390531058006723701332351243649482907427950525038970157237760920495857321955414434332973135599502194138946847679342492479094521017139200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G019082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (41390531058006723701332351243649482907427950525038970157237760920495857321955414434332973135599502194138946847679342492479094521017139200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1182126608261060091718642152762552717365405434694913379873352264027051598710998230724593158389028771902658207050350186486571717174958444941611309 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 41390531058006723701332351243649482907427950525038970157237760920495857321955414434332973135599502194138946847679342492479094521017139200000000000) * (404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 : Int) = (571890492360678529700908708240144126107461369918936225955220711997010950867472075809775422110588117414870402208052810208470070998716456398304552214924997 : Int) * 41390531058006723701332351243649482907427950525038970157237760920495857321955414434332973135599502194138946847679342492479094521017139200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) + ((q11EdgeS001G019082P01LogK : Rat) * L2.lo)) = N3.frac (571890492360678529700908708240144126107461369918936225955220711997010950867472075809775422110588117414870402208052810208470070998716456398304552214924997) (404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((121638406517880099352668553738327184185541347106776125035062190259635221607410602008636981788348117841964655088764320955464 : Int) * 3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000 + (7722752161671280507607313136707377173958070602564077655196130915281998245007688543812441789802612853708438776381280002393 : Int) * 4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875) * (8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000 : Int) = (236425321652212018343762410662021897107314559116784188434235868316061601683882509120945872470083788210124416153945168793870660565607766620332791 : Int) * 4259000861363665870039350704020881252839304505500630762447513826835800331091096051228842347450975806915044243535576513671875 * 3762775550727883972848395567604498446129813684094451832476160083681441574723219494030270285054500199467176986152667499316281320092467200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) = N3.frac (236425321652212018343762410662021897107314559116784188434235868316061601683882509120945872470083788210124416153945168793870660565607766620332791) (8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131366757264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((236425321652212018343762410662021897107314559116784188434235868316061601683882509120945872470083788210124416153945168793870660565607766620332791 : Int) * 1131366757264 + (1 : Int) * 8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000) * (8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000 : Int) = (236425321659528926109039520611818056110052263389601916432040132808895048404989536954554764284812835607821140175540099064422004781098326620332791 : Int) * 8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000 * 1131366757264 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) + ((q11EdgeS001G019082P01LogUp - q11EdgeS001G019082P01LogDown) / q11EdgeS001G019082P01LogDown)) = N3.frac (236425321659528926109039520611818056110052263389601916432040132808895048404989536954554764284812835607821140175540099064422004781098326620332791) (8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G019082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((236425321659528926109039520611818056110052263389601916432040132808895048404989536954554764284812835607821140175540099064422004781098326620332791 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000) * (404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 : Int) = (571890492361035800588695197619172944570230125629291647518713918062123271020093413464943121111359076741092213146515205845421401081000556721986298650882363 : Int) * 8278106211601344740266470248729896581485590105007794031447552184099171464391082886866594627119900438827789369535868498495818904203427840000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) + ((q11EdgeS001G019082P01LogUp - q11EdgeS001G019082P01LogDown) / q11EdgeS001G019082P01LogDown)) + ((q11EdgeS001G019082P01LogK : Rat) * L2.hi)) = N3.frac (571890492361035800588695197619172944570230125629291647518713918062123271020093413464943121111359076741092213146515205845421401081000556721986298650882363) (404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555649168092 : Int) * 404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 ≤ (571890492360678529700908708240144126107461369918936225955220711997010950867472075809775422110588117414870402208052810208470070998716456398304552214924997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320161820501948526329687063597128506329070683279400605271399548929794297609402177103696584585876248362167338793059479641202561708032412422969653221916672 rfl
  have hInt114 : (571890492360678529700908708240144126107461369918936225955220711997010950867472075809775422110588117414870402208052810208470070998716456398304552214924997 : Int) * 1099511627776 < ((1555649168092 : Int)+1) * 404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84042584361398384816136679016635975188780396066683087670375460059423059050318666981586356191462640252470814016309099386913595723775587577030346778083327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) + ((q11EdgeS001G019082P01LogK : Rat) * L2.lo))) = N3.frac (1555649168092) 1099511627776 := root129_rdn_cert (1555649168092 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555649168094 : Int)-1) * 404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 < (571890492361035800588695197619172944570230125629291647518713918062123271020093413464943121111359076741092213146515205845421401081000556721986298650882363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308780911025701189860374946996240667778204346716422849698267515221312659533641039612499811531768904730839979332568173473553571251229917600939680819314687 rfl
  have hInt118 : (571890492361035800588695197619172944570230125629291647518713918062123271020093413464943121111359076741092213146515205845421401081000556721986298650882363 : Int) * 1099511627776 ≤ (1555649168094 : Int) * 404204404863346911145823742613764481517851079346083692941775008989217356659720844085282940777338888614638152809368579028116157431808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95423493837645721285448795617523813739646732629660843243507493767904697126079804472783129245569983883798173476800405554562586180578082399060319180685312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) + ((q11EdgeS001G019082P01LogUp - q11EdgeS001G019082P01LogDown) / q11EdgeS001G019082P01LogDown)) + ((q11EdgeS001G019082P01LogK : Rat) * L2.hi))) = N3.frac (1555649168094) 1099511627776 := root129_rup_cert (1555649168094 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G019082P01LogPositive.lo = N3.frac (388912292023) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G019082P01LogPositive.hi = N3.frac (777824584047) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555649168092 : Int) * 274877906944 = (388912292023 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) + ((q11EdgeS001G019082P01LogK : Rat) * L2.lo))) = q11EdgeS001G019082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555649168094 : Int) * 549755813888 = (777824584047 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P01LogY * q11EdgeS001G019082P01LogP6) / ((1 : Rat) - (q11EdgeS001G019082P01LogY ^ 2))))) + ((q11EdgeS001G019082P01LogUp - q11EdgeS001G019082P01LogDown) / q11EdgeS001G019082P01LogDown)) + ((q11EdgeS001G019082P01LogK : Rat) * L2.hi))) = q11EdgeS001G019082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G019082P01LogValue : QI := ⟨((388912292023 : Rat) / 274877906944), ((777824584047 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P01LogValue_exact : logI q11EdgeS001G019082P01LogArgument = q11EdgeS001G019082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P01LogArgument q11EdgeS001G019082P01LogK q11EdgeS001G019082P01LogPositive q11EdgeS001G019082P01LogValue q11EdgeS001G019082P01LogK_exact q11EdgeS001G019082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P01LogArgument = N3.frac (100905122786199791003361655607589254208209) (24516001352623501030126667763418506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24516001352623501030126667763418506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24516001352623501030126667763418506249999 rfl
  have hInt7 : (0 : Int) * 24516001352623501030126667763418506250000 < (100905122786199791003361655607589254208209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100905122786199791003361655607589254208208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P01LogPositive.lo = N3.frac (388912292023) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G019082P01LogPositive.hi = N3.frac (777824584047) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G019082P01LogValue.lo = N3.frac (388912292023) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G019082P01LogValue.hi = N3.frac (777824584047) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (388912292023 : Int) * 274877906944 = (388912292023 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G019082P01LogPositive.lo = q11EdgeS001G019082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (777824584047 : Int) * 549755813888 = (777824584047 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G019082P01LogPositive.hi = q11EdgeS001G019082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P01AtanMagnitude : Rat := ((45319300850000992721 : Rat) / 2334350143750000000)
def q11EdgeS001G019082P01AtanReduced : Rat := ((2334350143750000000 : Rat) / 45319300850000992721)
def q11EdgeS001G019082P01AtanRatio : Rat := ((2334350143750000000 : Rat) / 45319300850000992721)
def q11EdgeS001G019082P01AtanDown : Rat := ((28317351307 : Rat) / 549755813888)
def q11EdgeS001G019082P01AtanUp : Rat := ((56634702615 : Rat) / 1099511627776)
def q11EdgeS001G019082P01AtanIndex : Nat := 0
theorem q11EdgeS001G019082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P01AtanArgument = q11EdgeS001G019082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P01AtanArgument = N3.frac (45319300850000992721) (2334350143750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2334350143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2334350143749999999 rfl
  have hInt5 : (0 : Int) * 2334350143750000000 ≤ (45319300850000992721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45319300850000992721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P01AtanMagnitude = N3.frac (45319300850000992721) (2334350143750000000) := rfl
  have hInt8 : (2334350143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2334350143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45319300850000992721 : Int) * 2334350143750000000 = (45319300850000992721 : Int) * 2334350143750000000 := rfl
  have hBridge11 : q11EdgeS001G019082P01AtanArgument = q11EdgeS001G019082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P01AtanMagnitude = q11EdgeS001G019082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P01AtanMagnitude = N3.frac (45319300850000992721) (2334350143750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2334350143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2334350143749999999 rfl
  have hInt5 : (1 : Int) * 2334350143750000000 < (45319300850000992721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42984950706250992720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2334350143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2334350143750000000 * (45319300850000992721 : Int) = (2334350143750000000 : Int) * 1 * (45319300850000992721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P01AtanMagnitude) = N3.frac (2334350143750000000) (45319300850000992721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P01AtanReduced = N3.frac (2334350143750000000) (45319300850000992721) := rfl
  have hInt14 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2334350143750000000 : Int) * 45319300850000992721 = (2334350143750000000 : Int) * 45319300850000992721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P01AtanMagnitude) = q11EdgeS001G019082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P01AtanIndex_exact : atIdx q11EdgeS001G019082P01AtanReduced = q11EdgeS001G019082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P01AtanReduced = N3.frac (2334350143750000000) (45319300850000992721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (45319300850000992721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45319300850000992720 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2334350143750000000 : Int) * 8 < (1 : Int) * 45319300850000992721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26644499700000992720 rfl
  have hBridge13 : q11EdgeS001G019082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P01AtanIndex]
theorem q11EdgeS001G019082P01AtanRatio_exact : (q11EdgeS001G019082P01AtanReduced - (q11EdgeS001G019082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P01AtanReduced * ((q11EdgeS001G019082P01AtanIndex : Rat) / 4)) = q11EdgeS001G019082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P01AtanReduced = N3.frac (2334350143750000000) (45319300850000992721) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2334350143750000000 : Int) * 1 - (0 : Int) * 45319300850000992721) * (45319300850000992721 : Int) = (2334350143750000000 : Int) * 45319300850000992721 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P01AtanReduced - ((q11EdgeS001G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2334350143750000000) (45319300850000992721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2334350143750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 45319300850000992721 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P01AtanReduced * ((q11EdgeS001G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P01AtanReduced * ((q11EdgeS001G019082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2334350143750000000 : Int) * 1 * (45319300850000992721 : Int) = (2334350143750000000 : Int) * 45319300850000992721 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P01AtanReduced - ((q11EdgeS001G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P01AtanReduced * ((q11EdgeS001G019082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2334350143750000000) (45319300850000992721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P01AtanRatio = N3.frac (2334350143750000000) (45319300850000992721) := rfl
  have hInt35 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45319300850000992721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2334350143750000000 : Int) * 45319300850000992721 = (2334350143750000000 : Int) * 45319300850000992721 := rfl
  have hBridge38 : ((q11EdgeS001G019082P01AtanReduced - ((q11EdgeS001G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P01AtanReduced * ((q11EdgeS001G019082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P01AtanDown_exact : rdn q11EdgeS001G019082P01AtanRatio = q11EdgeS001G019082P01AtanDown := by
  have hBridge1 : q11EdgeS001G019082P01AtanRatio = N3.frac (2334350143750000000) (45319300850000992721) := rfl
  have hInt2 : 0 < (45319300850000992721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56634702614 : Int) * 45319300850000992721 ≤ (2334350143750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39498448441386327306 rfl
  have hInt4 : (2334350143750000000 : Int) * 1099511627776 < ((56634702614 : Int)+1) * 45319300850000992721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5820852408614665414 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P01AtanRatio) = N3.frac (56634702614) 1099511627776 := root129_rdn_cert (56634702614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56634702614 : Int) * 549755813888 = (28317351307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P01AtanRatio) = q11EdgeS001G019082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P01AtanUp_exact : rup q11EdgeS001G019082P01AtanRatio = q11EdgeS001G019082P01AtanUp := by
  have hBridge1 : q11EdgeS001G019082P01AtanRatio = N3.frac (2334350143750000000) (45319300850000992721) := rfl
  have hInt2 : 0 < (45319300850000992721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56634702615 : Int)-1) * 45319300850000992721 < (2334350143750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39498448441386327305 rfl
  have hInt4 : (2334350143750000000 : Int) * 1099511627776 ≤ (56634702615 : Int) * 45319300850000992721 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5820852408614665415 rfl
  have hBridge5 : (rup q11EdgeS001G019082P01AtanRatio) = N3.frac (56634702615) 1099511627776 := root129_rup_cert (56634702615 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P01AtanUp = N3.frac (56634702615) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56634702615 : Int) * 1099511627776 = (56634702615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P01AtanRatio) = q11EdgeS001G019082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P01AtanH0 : Rat := ((1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G019082P01AtanH1 : Rat := ((1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G019082P01AtanH2 : Rat := ((2727922671988024933410992310080964956416929085273139722533456825126879691 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G019082P01AtanH3 : Rat := ((9024420858508663635852371319885250376216493625615 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G019082P01AtanH4 : Rat := ((3317329152474833738967743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G019082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P01AtanP1 : Rat := ((801872385044054608249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G019082P01AtanP2 : Rat := ((642999321896240572575673416237972858846001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G019082P01AtanP3 : Rat := ((515603399830648233695532361510521769147838579236740148275262249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G019082P01AtanP4 : Rat := ((413448127959025201040865619448304773348844621558970745496101508766170716397433692001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G019082P01AtanP5 : Rat := ((331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G019082P01AtanP6 : Rat := ((265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G019082P01AtanH6_exact : hsum (-q11EdgeS001G019082P01AtanDown ^ 2) 6 0 = q11EdgeS001G019082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge8 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (-801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P01AtanH5_exact : hsum (-q11EdgeS001G019082P01AtanDown ^ 2) 5 1 = q11EdgeS001G019082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge8 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (-801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-801872385044054608249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH6)) = q11EdgeS001G019082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P01AtanDown ^ 2) 5 0 q11EdgeS001G019082P01AtanH6 q11EdgeS001G019082P01AtanH5 q11EdgeS001G019082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b1b039a0b9cc35f : q11EdgeS001G019082P01AtanH4 = N3.frac (3317329152474833738967743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanH4_exact : hsum (-q11EdgeS001G019082P01AtanDown ^ 2) 4 2 = q11EdgeS001G019082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge8 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (-801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P01AtanH4 = N3.frac (3317329152474833738967743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2b1b039a0b9cc35f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-801872385044054608249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-801872385044054608249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH5) = N3.frac (-801872385044054608249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-801872385044054608249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317329152474833738967743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH5)) = N3.frac (3317329152474833738967743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317329152474833738967743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317329152474833738967743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH5)) = q11EdgeS001G019082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P01AtanDown ^ 2) 4 1 q11EdgeS001G019082P01AtanH5 q11EdgeS001G019082P01AtanH4 q11EdgeS001G019082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68fb3b5557e6b494 : q11EdgeS001G019082P01AtanH3 = N3.frac (9024420858508663635852371319885250376216493625615) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanH3_exact : hsum (-q11EdgeS001G019082P01AtanDown ^ 2) 3 3 = q11EdgeS001G019082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge8 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (-801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P01AtanH3 = N3.frac (9024420858508663635852371319885250376216493625615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_68fb3b5557e6b494
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P01AtanH4 = N3.frac (3317329152474833738967743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2b1b039a0b9cc35f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-801872385044054608249 : Int) * (3317329152474833738967743 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2660074639471167218989797506678686843512712007 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH4) = N3.frac (-2660074639471167218989797506678686843512712007) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2660074639471167218989797506678686843512712007 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024420858508663635852371319885250376216493625615 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH4)) = N3.frac (9024420858508663635852371319885250376216493625615) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024420858508663635852371319885250376216493625615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024420858508663635852371319885250376216493625615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH4)) = q11EdgeS001G019082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P01AtanDown ^ 2) 3 2 q11EdgeS001G019082P01AtanH4 q11EdgeS001G019082P01AtanH3 q11EdgeS001G019082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46cac6115b7a3a2b : q11EdgeS001G019082P01AtanH2 = N3.frac (2727922671988024933410992310080964956416929085273139722533456825126879691) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanH2_exact : hsum (-q11EdgeS001G019082P01AtanDown ^ 2) 2 4 = q11EdgeS001G019082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge8 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (-801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P01AtanH2 = N3.frac (2727922671988024933410992310080964956416929085273139722533456825126879691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_46cac6115b7a3a2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P01AtanH3 = N3.frac (9024420858508663635852371319885250376216493625615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_68fb3b5557e6b494
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-801872385044054608249 : Int) * (9024420858508663635852371319885250376216493625615 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1033776268207665282634202276147424550742013541266670662180553499528305 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH3) = N3.frac (-1033776268207665282634202276147424550742013541266670662180553499528305) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1033776268207665282634202276147424550742013541266670662180553499528305 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2727922671988024933410992310080964956416929085273139722533456825126879691 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH3)) = N3.frac (2727922671988024933410992310080964956416929085273139722533456825126879691) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2727922671988024933410992310080964956416929085273139722533456825126879691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2727922671988024933410992310080964956416929085273139722533456825126879691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH3)) = q11EdgeS001G019082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P01AtanDown ^ 2) 2 3 q11EdgeS001G019082P01AtanH3 q11EdgeS001G019082P01AtanH2 q11EdgeS001G019082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_807b9169b736e1f2 : q11EdgeS001G019082P01AtanH1 = N3.frac (1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanH1_exact : hsum (-q11EdgeS001G019082P01AtanDown ^ 2) 1 5 = q11EdgeS001G019082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge8 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (-801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P01AtanH1 = N3.frac (1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_807b9169b736e1f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P01AtanH2 = N3.frac (2727922671988024933410992310080964956416929085273139722533456825126879691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_46cac6115b7a3a2b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-801872385044054608249 : Int) * (2727922671988024933410992310080964956416929085273139722533456825126879691 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2187445859202787809441736353361948490234432424610686095309463352297470943656953019506759171059 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH2) = N3.frac (-2187445859202787809441736353361948490234432424610686095309463352297470943656953019506759171059) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2187445859202787809441736353361948490234432424610686095309463352297470943656953019506759171059 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH2)) = N3.frac (1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH2)) = q11EdgeS001G019082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P01AtanDown ^ 2) 1 4 q11EdgeS001G019082P01AtanH2 q11EdgeS001G019082P01AtanH1 q11EdgeS001G019082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d922daec76de51b9 : q11EdgeS001G019082P01AtanH0 = N3.frac (1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanH0_exact : hsum (-q11EdgeS001G019082P01AtanDown ^ 2) 0 6 = q11EdgeS001G019082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge8 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (-801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P01AtanH0 = N3.frac (1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d922daec76de51b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P01AtanH1 = N3.frac (1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_807b9169b736e1f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-801872385044054608249 : Int) * (1374522948386696288734224597701232187874789966750575669534619697939367586688396526487480523424781 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1102191994920626125338397660847881028660433321993767852101049683871198827065436326106597536168055815035181194773618469 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH1) = N3.frac (-1102191994920626125338397660847881028660433321993767852101049683871198827065436326106597536168055815035181194773618469) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1102191994920626125338397660847881028660433321993767852101049683871198827065436326106597536168055815035181194773618469 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH1)) = N3.frac (1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P01AtanDown ^ 2)) * q11EdgeS001G019082P01AtanH1)) = q11EdgeS001G019082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P01AtanDown ^ 2) 0 5 q11EdgeS001G019082P01AtanH1 q11EdgeS001G019082P01AtanH0 q11EdgeS001G019082P01AtanH1_exact hBridge33
theorem q11EdgeS001G019082P01AtanP0_exact : (q11EdgeS001G019082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_93c2d3998cb581e3 : q11EdgeS001G019082P01AtanP1 = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanP1_exact : (q11EdgeS001G019082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P01AtanP1 = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_93c2d3998cb581e3
  have hBridge2 : q11EdgeS001G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge10 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (801872385044054608249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P01AtanP0 * (q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (801872385044054608249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (801872385044054608249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P01AtanP0 * (q11EdgeS001G019082P01AtanDown ^ 2)) = q11EdgeS001G019082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01AtanDown ^ 2) 0 q11EdgeS001G019082P01AtanP0 q11EdgeS001G019082P01AtanP1 q11EdgeS001G019082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_26b7f005420002eb : q11EdgeS001G019082P01AtanP2 = N3.frac (642999321896240572575673416237972858846001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanP2_exact : (q11EdgeS001G019082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P01AtanP2 = N3.frac (642999321896240572575673416237972858846001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_26b7f005420002eb
  have hBridge2 : q11EdgeS001G019082P01AtanP1 = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_93c2d3998cb581e3
  have hBridge3 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge10 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (801872385044054608249 : Int) * (801872385044054608249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (642999321896240572575673416237972858846001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P01AtanP1 * (q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (642999321896240572575673416237972858846001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (642999321896240572575673416237972858846001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (642999321896240572575673416237972858846001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P01AtanP1 * (q11EdgeS001G019082P01AtanDown ^ 2)) = q11EdgeS001G019082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01AtanDown ^ 2) 1 q11EdgeS001G019082P01AtanP1 q11EdgeS001G019082P01AtanP2 q11EdgeS001G019082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef2b071f4cb51353 : q11EdgeS001G019082P01AtanP3 = N3.frac (515603399830648233695532361510521769147838579236740148275262249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanP3_exact : (q11EdgeS001G019082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P01AtanP3 = N3.frac (515603399830648233695532361510521769147838579236740148275262249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef2b071f4cb51353
  have hBridge2 : q11EdgeS001G019082P01AtanP2 = N3.frac (642999321896240572575673416237972858846001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_26b7f005420002eb
  have hBridge3 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge10 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (642999321896240572575673416237972858846001 : Int) * (801872385044054608249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (515603399830648233695532361510521769147838579236740148275262249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P01AtanP2 * (q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (515603399830648233695532361510521769147838579236740148275262249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (515603399830648233695532361510521769147838579236740148275262249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (515603399830648233695532361510521769147838579236740148275262249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P01AtanP2 * (q11EdgeS001G019082P01AtanDown ^ 2)) = q11EdgeS001G019082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01AtanDown ^ 2) 2 q11EdgeS001G019082P01AtanP2 q11EdgeS001G019082P01AtanP3 q11EdgeS001G019082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_513ed242b42b0fc7 : q11EdgeS001G019082P01AtanP4 = N3.frac (413448127959025201040865619448304773348844621558970745496101508766170716397433692001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanP4_exact : (q11EdgeS001G019082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P01AtanP4 = N3.frac (413448127959025201040865619448304773348844621558970745496101508766170716397433692001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_513ed242b42b0fc7
  have hBridge2 : q11EdgeS001G019082P01AtanP3 = N3.frac (515603399830648233695532361510521769147838579236740148275262249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef2b071f4cb51353
  have hBridge3 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge10 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (515603399830648233695532361510521769147838579236740148275262249 : Int) * (801872385044054608249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (413448127959025201040865619448304773348844621558970745496101508766170716397433692001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P01AtanP3 * (q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (413448127959025201040865619448304773348844621558970745496101508766170716397433692001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (413448127959025201040865619448304773348844621558970745496101508766170716397433692001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (413448127959025201040865619448304773348844621558970745496101508766170716397433692001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P01AtanP3 * (q11EdgeS001G019082P01AtanDown ^ 2)) = q11EdgeS001G019082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01AtanDown ^ 2) 3 q11EdgeS001G019082P01AtanP3 q11EdgeS001G019082P01AtanP4 q11EdgeS001G019082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8f7da040397c969 : q11EdgeS001G019082P01AtanP5 = N3.frac (331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanP5_exact : (q11EdgeS001G019082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P01AtanP5 = N3.frac (331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8f7da040397c969
  have hBridge2 : q11EdgeS001G019082P01AtanP4 = N3.frac (413448127959025201040865619448304773348844621558970745496101508766170716397433692001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_513ed242b42b0fc7
  have hBridge3 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge10 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (413448127959025201040865619448304773348844621558970745496101508766170716397433692001 : Int) * (801872385044054608249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P01AtanP4 * (q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P01AtanP4 * (q11EdgeS001G019082P01AtanDown ^ 2)) = q11EdgeS001G019082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01AtanDown ^ 2) 4 q11EdgeS001G019082P01AtanP4 q11EdgeS001G019082P01AtanP5 q11EdgeS001G019082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a43a228fafa784f : q11EdgeS001G019082P01AtanP6 = N3.frac (265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanP6_exact : (q11EdgeS001G019082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P01AtanP6 = N3.frac (265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6a43a228fafa784f
  have hBridge2 : q11EdgeS001G019082P01AtanP5 = N3.frac (331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b8f7da040397c969
  have hBridge3 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28317351307 : Int) * (28317351307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (801872385044054608249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P01AtanDown ^ 2) = (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanDown) := pow_two q11EdgeS001G019082P01AtanDown
  have hBridge10 : (q11EdgeS001G019082P01AtanDown ^ 2) = N3.frac (801872385044054608249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (331532636458503015542260675887288334716770255980954375455738040880909952800200252738941914275057779916249 : Int) * (801872385044054608249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P01AtanP5 * (q11EdgeS001G019082P01AtanDown ^ 2)) = N3.frac (265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P01AtanP5 * (q11EdgeS001G019082P01AtanDown ^ 2)) = q11EdgeS001G019082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P01AtanDown ^ 2) 5 q11EdgeS001G019082P01AtanP5 q11EdgeS001G019082P01AtanP6 q11EdgeS001G019082P01AtanP5_exact hBridge19
def q11EdgeS001G019082P01AtanSeries : QI := ⟨((138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Rat) / (6435 * 2 ^ 507)), ((138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G019082P01AtanShifted : QI := ⟨((138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Rat) / (6435 * 2 ^ 507)), ((138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G019082P01AtanPositive : QI := ⟨((78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103 : Rat) / (122737884521484375 * 2 ^ 507)), ((78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G019082P01AtanValue : QI := ⟨((417631032801 : Rat) / 274877906944), ((835262065603 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8cf4b62755ee092c : q11EdgeS001G019082P01AtanSeries.lo = N3.frac (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_319cf2b78ea8687a : q11EdgeS001G019082P01AtanSeries.hi = N3.frac (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanSeries_exact : atser q11EdgeS001G019082P01AtanRatio = q11EdgeS001G019082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P01AtanRatio q11EdgeS001G019082P01AtanDown q11EdgeS001G019082P01AtanUp q11EdgeS001G019082P01AtanH0 q11EdgeS001G019082P01AtanP6 q11EdgeS001G019082P01AtanSeries
    q11EdgeS001G019082P01AtanDown_exact q11EdgeS001G019082P01AtanUp_exact q11EdgeS001G019082P01AtanH0_exact q11EdgeS001G019082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P01AtanDown = N3.frac (28317351307) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G019082P01AtanUp = N3.frac (56634702615) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P01AtanH0 = N3.frac (1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d922daec76de51b9
  have hBridge7 : q11EdgeS001G019082P01AtanP6 = N3.frac (265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6a43a228fafa784f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28317351307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28317351307 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (28317351307 : Int) * (1247153364306856475319661592711701804316265706766351582588500885362633266893966195843497357418586071685718793538146312411 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (35316079950784209360454632445172410762649464952859424730834003989294220309241533486282677861548244443141584771431890634108861171177 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanH0) = N3.frac (35316079950784209360454632445172410762649464952859424730834003989294220309241533486282677861548244443141584771431890634108861171177) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28317351307 : Int) * (265846865916923307023502121560151340522067312725363299620654518992247765052309239974636037879371003294401497209915009724538001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7528079096034441961560730081678624441650364880345544164562773847580583572571837979963936454092707988476621542799943653982063872588517307 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanP6) = N3.frac (7528079096034441961560730081678624441650364880345544164562773847580583572571837979963936454092707988476621542799943653982063872588517307) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7528079096034441961560730081678624441650364880345544164562773847580583572571837979963936454092707988476621542799943653982063872588517307 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7528079096034441961560730081678624441650364880345544164562773847580583572571837979963936454092707988476621542799943653982063872588517307 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanP6) / (13 : Rat)) = N3.frac (7528079096034441961560730081678624441650364880345544164562773847580583572571837979963936454092707988476621542799943653982063872588517307) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((35316079950784209360454632445172410762649464952859424730834003989294220309241533486282677861548244443141584771431890634108861171177 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7528079096034441961560730081678624441650364880345544164562773847580583572571837979963936454092707988476621542799943653982063872588517307 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanH0) - ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanP6) / (13 : Rat))) = N3.frac (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((35316079950784209360454632445172410762649464952859424730834003989294220309241533486282677861548244443141584771431890634108861171177 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7528079096034441961560730081678624441650364880345544164562773847580583572571837979963936454092707988476621542799943653982063872588517307 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138757192925252116195328610257750804833372323589846646903644491054595337942116526989787252867102473423041328045447849068730106639236979154250733540015106709 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanH0) + ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanP6) / (13 : Rat))) = N3.frac (138757192925252116195328610257750804833372323589846646903644491054595337942116526989787252867102473423041328045447849068730106639236979154250733540015106709) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56634702615 : Int) * 549755813888 - (28317351307 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G019082P01AtanUp - q11EdgeS001G019082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((138757192925252116195328610257750804833372323589846646903644491054595337942116526989787252867102473423041328045447849068730106639236979154250733540015106709 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanH0) + ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P01AtanUp - q11EdgeS001G019082P01AtanDown)) = N3.frac (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P01AtanSeries.lo = N3.frac (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cf4b62755ee092c
  have hBridge52 : q11EdgeS001G019082P01AtanSeries.hi = N3.frac (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_319cf2b78ea8687a
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanH0) - ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanP6) / (13 : Rat))) = q11EdgeS001G019082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanH0) + ((q11EdgeS001G019082P01AtanDown * q11EdgeS001G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P01AtanUp - q11EdgeS001G019082P01AtanDown)) = q11EdgeS001G019082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_19c42ab1293ebc3b : q11EdgeS001G019082P01AtanShifted.lo = N3.frac (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a336b876fffcf59 : q11EdgeS001G019082P01AtanShifted.hi = N3.frac (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanShifted_exact : atanS q11EdgeS001G019082P01AtanReduced = q11EdgeS001G019082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P01AtanReduced q11EdgeS001G019082P01AtanRatio q11EdgeS001G019082P01AtanIndex q11EdgeS001G019082P01AtanSeries q11EdgeS001G019082P01AtanShifted
    q11EdgeS001G019082P01AtanIndex_exact q11EdgeS001G019082P01AtanRatio_exact q11EdgeS001G019082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P01AtanSeries.lo = N3.frac (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cf4b62755ee092c
  have hBridge5 : q11EdgeS001G019082P01AtanSeries.hi = N3.frac (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_319cf2b78ea8687a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P01AtanSeries.lo) = N3.frac (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P01AtanSeries.hi) = N3.frac (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P01AtanShifted.lo = N3.frac (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19c42ab1293ebc3b
  have hBridge17 : q11EdgeS001G019082P01AtanShifted.hi = N3.frac (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a336b876fffcf59
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P01AtanSeries.lo) = q11EdgeS001G019082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P01AtanSeries.hi) = q11EdgeS001G019082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7cd7be78b47ef6d5 : q11EdgeS001G019082P01AtanPositive.lo = N3.frac (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_808c1216cb0e6c2b : q11EdgeS001G019082P01AtanPositive.hi = N3.frac (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P01AtanPositive_exact : atanP q11EdgeS001G019082P01AtanMagnitude = q11EdgeS001G019082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P01AtanMagnitude q11EdgeS001G019082P01AtanReduced q11EdgeS001G019082P01AtanShifted q11EdgeS001G019082P01AtanPositive
    q11EdgeS001G019082P01AtanReduced_exact q11EdgeS001G019082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P01AtanMagnitude = N3.frac (45319300850000992721) (2334350143750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2334350143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2334350143749999999 rfl
  have hInt7 : (1 : Int) * 2334350143750000000 < (45319300850000992721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42984950706250992720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P01AtanShifted.lo = N3.frac (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19c42ab1293ebc3b
  have hBridge24 : q11EdgeS001G019082P01AtanShifted.hi = N3.frac (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a336b876fffcf59
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (138757192927704319799000901518607809004968884280458491269861420907595664484498029326128218658786332037935562766445589095801182276240422479872830722137418389 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P01AtanShifted.hi) = N3.frac (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (138757192925252108742530305183653262888249542728008449669783259512506615024970417885009516020982873258744238493666940476874779267292761712007499677382972779 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P01AtanShifted.lo) = N3.frac (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P01AtanPositive.lo = N3.frac (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cd7be78b47ef6d5
  have hBridge46 : q11EdgeS001G019082P01AtanPositive.hi = N3.frac (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_808c1216cb0e6c2b
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P01AtanShifted.hi) = q11EdgeS001G019082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P01AtanShifted.lo) = q11EdgeS001G019082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P01AtanValue_exact : atanI q11EdgeS001G019082P01AtanArgument = q11EdgeS001G019082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P01AtanArgument q11EdgeS001G019082P01AtanMagnitude q11EdgeS001G019082P01AtanPositive q11EdgeS001G019082P01AtanValue
    q11EdgeS001G019082P01AtanMagnitude_exact q11EdgeS001G019082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P01AtanArgument = N3.frac (45319300850000992721) (2334350143750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2334350143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2334350143749999999 rfl
  have hInt7 : (0 : Int) * 2334350143750000000 ≤ (45319300850000992721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45319300850000992721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P01AtanPositive.lo = N3.frac (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cd7be78b47ef6d5
  have hBridge10 : q11EdgeS001G019082P01AtanPositive.hi = N3.frac (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_808c1216cb0e6c2b
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1670524131204 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47035268012473504859025438171201441338948655476923574387907275816893735351680968001294798714090656762307662379479754838614770859868129755933099734854375106028751896444928 rfl
  have hInt13 : (78133874789470960976116707755599581478213969126754914842898045762709972670323322596021701492430418520348133081469216584272344098376612322022528002814334323830361222559103 : Int) * 1099511627776 < ((1670524131204 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4391168906012024763862441953519263115431450886082094362886132273190788524940322918319075905336084573790862553041849304315680912282193740888602108499224893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P01AtanPositive.lo) = N3.frac (1670524131204) 1099511627776 := root129_rdn_cert (1670524131204 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1670524131206 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47035424591702042521382551525997345147973743790813492298553660228783288467806782289477982802265852480273366923930561214237113491621785524580479349305023887170034410192895 rfl
  have hInt17 : (78133874789517733190433108821702830394728969698956926446226124604825619175460491453815239015030906619751945181326807303490342883945967412436760092698386982154618657557121 : Int) * 1099511627776 ≤ (1670524131206 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4391012326783487101505328598723359306406362572192176452239747861301235408814508630135891817160888855825158008591042928693338280528537972241222494048576112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G019082P01AtanPositive.hi) = N3.frac (1670524131206) 1099511627776 := root129_rup_cert (1670524131206 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P01AtanValue.lo = N3.frac (417631032801) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G019082P01AtanValue.hi = N3.frac (835262065603) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670524131204 : Int) * 274877906944 = (417631032801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P01AtanPositive.lo) = q11EdgeS001G019082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670524131206 : Int) * 549755813888 = (835262065603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P01AtanPositive.hi) = q11EdgeS001G019082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P01 : EV := ⟨⟨((-477425469789 : Rat) / 1099511627776), ((-238712734893 : Rat) / 549755813888)⟩, ⟨((388912292023 : Rat) / 549755813888), ((777824584047 : Rat) / 1099511627776)⟩, ⟨((417631032801 : Rat) / 274877906944), ((835262065603 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G019082P01AtU_exact : edge q11EdgeS001G019082P01U q11EdgeS001G019082Y = q11EdgeS001G019082P01 := by
  refine q11Edge082_exact q11EdgeS001G019082P01U q11EdgeS001G019082Y q11EdgeS001G019082P01LogArgument q11EdgeS001G019082P01AtanArgument q11EdgeS001G019082P01LogValue q11EdgeS001G019082P01AtanValue q11EdgeS001G019082P01
    q11EdgeS001G019082P01LogArgument_exact q11EdgeS001G019082P01AtanArgument_exact q11EdgeS001G019082P01LogValue_exact q11EdgeS001G019082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P01U = N3.frac (317235105950006949047) (156575864527785702500) := rfl
  have hBridge5 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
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
  have hInt17 : 0 < (156575864527785702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156575864527785702499 rfl
  have hInt18 : (0 : Int) * 156575864527785702500 ≤ (317235105950006949047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317235105950006949047 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P01LogValue.lo = N3.frac (388912292023) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G019082P01LogValue.hi = N3.frac (777824584047) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (388912292023 : Int) * (549755813888 : Int) = (388912292023 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.lo) = N3.frac (388912292023) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (777824584047 : Int) * (1099511627776 : Int) = (777824584047 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.hi) = N3.frac (777824584047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P01AtanValue.lo = N3.frac (417631032801) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G019082P01AtanValue.hi = N3.frac (835262065603) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((388912292023 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160843521865 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160843521865) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17215698367738011533667467264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317235105950006949047 : Int) * (-160843521865 : Int) * (17215698367738011533667467264000 : Int) = (-10205042340043106861188617082531 : Int) * 156575864527785702500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.lo) - (1 : Rat))) = N3.frac (-10205042340043106861188617082531) (17215698367738011533667467264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537990573991812860427108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (417631032801 : Int) * (537990573991812860427108352 : Int) = (85303492877179090075078125 : Int) * 62630345811114281 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P01AtanValue.lo) = N3.frac (85303492877179090075078125) (537990573991812860427108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17215698367738011533667467264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537990573991812860427108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17215698367738011533667467264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10205042340043106861188617082531 : Int) * 537990573991812860427108352 + (85303492877179090075078125 : Int) * 17215698367738011533667467264000) * (17215698367738011533667467264000 : Int) = (-7475330567973375978786117082531 : Int) * 17215698367738011533667467264000 * 537990573991812860427108352 := rfl
  have hBridge57 : ((q11EdgeS001G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P01AtanValue.lo)) = N3.frac (-7475330567973375978786117082531) (17215698367738011533667467264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((777824584047 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321687043729 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.hi) - (1 : Rat)) = N3.frac (-321687043729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156575864527785702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317235105950006949047 : Int) * (-321687043729 : Int) * (172156983677380115336674672640000 : Int) = (-102050423400113833505936163876263 : Int) * 156575864527785702500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.hi) - (1 : Rat))) = N3.frac (-102050423400113833505936163876263) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (835262065603 : Int) * (1075981147983625720854216704 : Int) = (170606985754562435787734375 : Int) * 62630345811114281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P01AtanValue.hi) = N3.frac (170606985754562435787734375) (1075981147983625720854216704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-102050423400113833505936163876263 : Int) * 1075981147983625720854216704 + (170606985754562435787734375 : Int) * 172156983677380115336674672640000) * (172156983677380115336674672640000 : Int) = (-74753305679383843779898663876263 : Int) * 172156983677380115336674672640000 * 1075981147983625720854216704 := rfl
  have hBridge77 : ((q11EdgeS001G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P01AtanValue.hi)) = N3.frac (-74753305679383843779898663876263) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17215698367738011533667467264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-477425469789 : Int) * 17215698367738011533667467264000 ≤ (-7475330567973375978786117082531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6943401868710110656798543314944 rfl
  have hInt80 : (-7475330567973375978786117082531 : Int) * 1099511627776 < ((-477425469789 : Int)+1) * 17215698367738011533667467264000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10272296499027900876868923949055 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P01AtanValue.lo))) = N3.frac (-477425469789) 1099511627776 := root129_rdn_cert (-477425469789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172156983677380115336674672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-477425469786 : Int)-1) * 172156983677380115336674672640000 < (-74753305679383843779898663876263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109856770832076668619014549798911 rfl
  have hInt84 : (-74753305679383843779898663876263 : Int) * 1099511627776 ≤ (-477425469786 : Int) * 172156983677380115336674672640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62300212845303446717660122841088 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P01AtanValue.hi))) = N3.frac (-477425469786) 1099511627776 := root129_rup_cert (-477425469786 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P01.g.lo = N3.frac (-477425469789) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-477425469789 : Int) * 1099511627776 = (-477425469789 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P01AtanValue.lo))) = q11EdgeS001G019082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P01.g.hi = N3.frac (-238712734893) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-477425469786 : Int) * 549755813888 = (-238712734893 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P01AtanValue.hi))) = q11EdgeS001G019082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P01.l.lo = N3.frac (388912292023) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (388912292023 : Int) * 549755813888 = (388912292023 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.lo) = q11EdgeS001G019082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P01.l.hi = N3.frac (777824584047) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (777824584047 : Int) * 1099511627776 = (777824584047 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P01LogValue.hi) = q11EdgeS001G019082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P01.a.lo = N3.frac (417631032801) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417631032801 : Int) * 274877906944 = (417631032801 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G019082P01AtanValue.lo = q11EdgeS001G019082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P01.a.hi = N3.frac (835262065603) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (835262065603 : Int) * 549755813888 = (835262065603 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G019082P01AtanValue.hi = q11EdgeS001G019082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P01_exact : edge (q11EdgeS001G019082X - pinnedEdge 1) q11EdgeS001G019082Y = q11EdgeS001G019082P01 := by
  rw [q11EdgeS001G019082P01U_exact]
  exact q11EdgeS001G019082P01AtU_exact

end Li2Lean.P0.Q11Data
end
