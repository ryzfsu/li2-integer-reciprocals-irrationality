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
def q11EdgeS001G019082P04U : Rat := ((517038313504174621219 : Rat) / 313151729055571405000)
def q11EdgeS001G019082P04LogArgument : Rat := ((268396658987591787029319825775322125045961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082P04AtanArgument : Rat := ((517038313504174621219 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082P04U_exact : q11EdgeS001G019082X - pinnedEdge 4 = q11EdgeS001G019082P04U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (24 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (517038313504174621219 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 4) = N3.frac (517038313504174621219) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P04U = N3.frac (517038313504174621219) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517038313504174621219 : Int) * 313151729055571405000 = (517038313504174621219 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 4) = q11EdgeS001G019082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P04LogArgument_exact : q11EdgeS001G019082P04U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P04LogArgument := by
  have hBridge1 : q11EdgeS001G019082P04U = N3.frac (517038313504174621219) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517038313504174621219 : Int) * (517038313504174621219 : Int) * (98064005410494004120506671053674025000000 : Int) = (267328617631241160479163575775322125045961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082P04U * q11EdgeS001G019082P04U) = N3.frac (267328617631241160479163575775322125045961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04U ^ 2) = (q11EdgeS001G019082P04U * q11EdgeS001G019082P04U) := pow_two q11EdgeS001G019082P04U
  have hBridge8 : (q11EdgeS001G019082P04U ^ 2) = N3.frac (267328617631241160479163575775322125045961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((267328617631241160479163575775322125045961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (268396658987591787029319825775322125045961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P04U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (268396658987591787029319825775322125045961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P04LogArgument = N3.frac (268396658987591787029319825775322125045961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268396658987591787029319825775322125045961 : Int) * 98064005410494004120506671053674025000000 = (268396658987591787029319825775322125045961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082P04U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P04AtanArgument_exact : q11EdgeS001G019082P04U / q11EdgeS001G019082Y = q11EdgeS001G019082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P04U = N3.frac (517038313504174621219) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (517038313504174621219 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (517038313504174621219 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P04U / q11EdgeS001G019082Y) = N3.frac (517038313504174621219) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P04AtanArgument = N3.frac (517038313504174621219) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517038313504174621219 : Int) * 32680902012500000000 = (517038313504174621219 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082P04U / q11EdgeS001G019082Y) = q11EdgeS001G019082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P04LogK : Int := 2
def q11EdgeS001G019082P04LogDown : Rat := ((188082037707 : Rat) / 274877906944)
def q11EdgeS001G019082P04LogUp : Rat := ((752328150829 : Rat) / 1099511627776)
def q11EdgeS001G019082P04LogY : Rat := ((-86795869237 : Rat) / 462959944651)
theorem q11EdgeS001G019082P04LogK_exact : logRed q11EdgeS001G019082P04LogArgument = q11EdgeS001G019082P04LogK := by
  have hBridge1 : q11EdgeS001G019082P04LogArgument = N3.frac (268396658987591787029319825775322125045961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8159826133499374566271281109506248500359 : Int) * 268396658987591787029319825775322125045961 + (22333067703927459067463653982737670190328 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P04LogArgument.num = (268396658987591787029319825775322125045961 : Int) ∧ q11EdgeS001G019082P04LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-8159826133499374566271281109506248500359) (22333067703927459067463653982737670190328) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268396658987591787029319825775322125045961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268396658987591787029319825775322125045961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268396658987591787029319825775322125045961 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196128010820988008241013342107348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268396658987591787029319825775322125045961 : Int) * 1 * (196128010820988008241013342107348050000000 : Int) = (268396658987591787029319825775322125045961 : Int) * 98064005410494004120506671053674025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P04LogArgument / pow2z (1 : Int)) = N3.frac (268396658987591787029319825775322125045961) (196128010820988008241013342107348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (196128010820988008241013342107348050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196128010820988008241013342107348049999999 rfl
  have hInt41 : (4 : Int) * 196128010820988008241013342107348050000000 < (268396658987591787029319825775322125045961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20677933678823328123906108896574175137882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G019082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268396658987591787029319825775322125045961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G019082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G019082P04LogDown_exact : rdn (q11EdgeS001G019082P04LogArgument / pow2z q11EdgeS001G019082P04LogK) = q11EdgeS001G019082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogArgument = N3.frac (268396658987591787029319825775322125045961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268396658987591787029319825775322125045961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (268396658987591787029319825775322125045961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P04LogArgument / pow2z q11EdgeS001G019082P04LogK) = N3.frac (268396658987591787029319825775322125045961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392256021641976016482026684214696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752328150828 : Int) * 392256021641976016482026684214696100000000 ≤ (268396658987591787029319825775322125045961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31261198967379843338536705048627124212736 rfl
  have hInt18 : (268396658987591787029319825775322125045961 : Int) * 1099511627776 < ((752328150828 : Int)+1) * 392256021641976016482026684214696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360994822674596173143489979166068975787263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P04LogArgument / pow2z q11EdgeS001G019082P04LogK)) = N3.frac (752328150828) 1099511627776 := root129_rdn_cert (752328150828 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P04LogDown = N3.frac (188082037707) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752328150828 : Int) * 274877906944 = (188082037707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P04LogArgument / pow2z q11EdgeS001G019082P04LogK)) = q11EdgeS001G019082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P04LogUp_exact : rup (q11EdgeS001G019082P04LogArgument / pow2z q11EdgeS001G019082P04LogK) = q11EdgeS001G019082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogArgument = N3.frac (268396658987591787029319825775322125045961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268396658987591787029319825775322125045961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (268396658987591787029319825775322125045961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P04LogArgument / pow2z q11EdgeS001G019082P04LogK) = N3.frac (268396658987591787029319825775322125045961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392256021641976016482026684214696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752328150829 : Int)-1) * 392256021641976016482026684214696100000000 < (268396658987591787029319825775322125045961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31261198967379843338536705048627124212735 rfl
  have hInt18 : (268396658987591787029319825775322125045961 : Int) * 1099511627776 ≤ (752328150829 : Int) * 392256021641976016482026684214696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360994822674596173143489979166068975787264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P04LogArgument / pow2z q11EdgeS001G019082P04LogK)) = N3.frac (752328150829) 1099511627776 := root129_rup_cert (752328150829 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P04LogUp = N3.frac (752328150829) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752328150829 : Int) * 1099511627776 = (752328150829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P04LogArgument / pow2z q11EdgeS001G019082P04LogK)) = q11EdgeS001G019082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P04LogY_exact : logCoordinate q11EdgeS001G019082P04LogDown = q11EdgeS001G019082P04LogY := by
  have hBridge1 : q11EdgeS001G019082P04LogDown = N3.frac (188082037707) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((188082037707 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-86795869237 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P04LogDown - (1 : Rat)) = N3.frac (-86795869237) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((188082037707 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (462959944651 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P04LogDown + (1 : Rat)) = N3.frac (462959944651) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86795869237 : Int) * 274877906944 * (462959944651 : Int) = (-86795869237 : Int) * 274877906944 * (462959944651 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P04LogDown - (1 : Rat)) / (q11EdgeS001G019082P04LogDown + (1 : Rat))) = N3.frac (-86795869237) (462959944651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P04LogDown = ((q11EdgeS001G019082P04LogDown - (1 : Rat)) / (q11EdgeS001G019082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P04LogDown = N3.frac (-86795869237) (462959944651) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt23 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86795869237 : Int) * 462959944651 = (-86795869237 : Int) * 462959944651 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P04LogDown = q11EdgeS001G019082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P04LogH0 : Rat := ((20597486199144749437400848632162073873458551351529915966341117481730708650951795592440002513705099069808455562905289404 : Rat) / 20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045)
def q11EdgeS001G019082P04LogH1 : Rat := ((32339537312094288808456025718981445379844943083962957681202327860632028552071797742355309914511 : Rat) / 94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045)
def q11EdgeS001G019082P04LogH2 : Rat := ((90901483210491069690406334397201605221447911092555393858135725102114784 : Rat) / 443070686767509110274244765736049772120432579108319475194889729011493045)
def q11EdgeS001G019082P04LogH3 : Rat := ((425071276112539830603301865061250632954300642205 : Rat) / 2894104571073613410065307312954667293206494606863)
def q11EdgeS001G019082P04LogH4 : Rat := ((220495701828480404117212 : Rat) / 1928987193161312851606209)
def q11EdgeS001G019082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P04LogP1 : Rat := ((7533522916606402962169 : Rat) / 214331910351256983511801)
def q11EdgeS001G019082P04LogP2 : Rat := ((56753967535033844280028609682135337645184561 : Rat) / 45938167794819260477227100205629639574706263601)
def q11EdgeS001G019082P04LogP3 : Rat := ((427557315033513272747258834631062868002708949612090770889105872809 : Rat) / 9846015261500202450538772571912217158231835091295988337664216200255401)
def q11EdgeS001G019082P04LogP4 : Rat := ((3221012830967675570564979470977481899330322465398682488926323194521243306127231752762721 : Rat) / 2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201)
def q11EdgeS001G019082P04LogP5 : Rat := ((24265573976778250087987802872357597544675608936401079406954100090382944021076636353713121166485703863796501849 : Rat) / 452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001)
def q11EdgeS001G019082P04LogP6 : Rat := ((182805257638666914826484461340004672596058727468355568852661864873683532110953954846832260251055169161700032870874998923453685550481 : Rat) / 96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801)
theorem q11EdgeS001G019082P04LogH6_exact : hsum (q11EdgeS001G019082P04LogY ^ 2) 6 0 = q11EdgeS001G019082P04LogH6 := by
  have hBridge1 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt2 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge6 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge8 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P04LogH5_exact : hsum (q11EdgeS001G019082P04LogY ^ 2) 5 1 = q11EdgeS001G019082P04LogH5 := by
  have hBridge1 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt2 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge6 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge8 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7533522916606402962169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214331910351256983511801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH6)) = q11EdgeS001G019082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 5 0 q11EdgeS001G019082P04LogH6 q11EdgeS001G019082P04LogH5 q11EdgeS001G019082P04LogH6_exact hBridge32
theorem q11EdgeS001G019082P04LogH4_exact : hsum (q11EdgeS001G019082P04LogY ^ 2) 4 2 = q11EdgeS001G019082P04LogH4 := by
  have hBridge1 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt2 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge6 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge8 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogH4 = N3.frac (220495701828480404117212) (1928987193161312851606209) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7533522916606402962169 : Int) * (1 : Int) * (214331910351256983511801 : Int) = (684865719691491178379 : Int) * 214331910351256983511801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH5) = N3.frac (684865719691491178379) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1928987193161312851606209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214331910351256983511801 + (684865719691491178379 : Int) * 9) * (1928987193161312851606209 : Int) = (220495701828480404117212 : Int) * 9 * 214331910351256983511801 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH5)) = N3.frac (220495701828480404117212) (1928987193161312851606209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1928987193161312851606209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1928987193161312851606209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220495701828480404117212 : Int) * 1928987193161312851606209 = (220495701828480404117212 : Int) * 1928987193161312851606209 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH5)) = q11EdgeS001G019082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 4 1 q11EdgeS001G019082P04LogH5 q11EdgeS001G019082P04LogH4 q11EdgeS001G019082P04LogH5_exact hBridge32
theorem q11EdgeS001G019082P04LogH3_exact : hsum (q11EdgeS001G019082P04LogY ^ 2) 3 3 = q11EdgeS001G019082P04LogH3 := by
  have hBridge1 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt2 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge6 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge8 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogH3 = N3.frac (425071276112539830603301865061250632954300642205) (2894104571073613410065307312954667293206494606863) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P04LogH4 = N3.frac (220495701828480404117212) (1928987193161312851606209) := rfl
  have hInt19 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1928987193161312851606209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (413443510153373344295043901850666756172356372409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7533522916606402962169 : Int) * (220495701828480404117212 : Int) * (413443510153373344295043901850666756172356372409 : Int) = (1661109422738069472608280458654839540277752828 : Int) * 214331910351256983511801 * 1928987193161312851606209 := rfl
  have hBridge23 : ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH4) = N3.frac (1661109422738069472608280458654839540277752828) (413443510153373344295043901850666756172356372409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (413443510153373344295043901850666756172356372409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2894104571073613410065307312954667293206494606863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 413443510153373344295043901850666756172356372409 + (1661109422738069472608280458654839540277752828 : Int) * 7) * (2894104571073613410065307312954667293206494606863 : Int) = (425071276112539830603301865061250632954300642205 : Int) * 7 * 413443510153373344295043901850666756172356372409 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH4)) = N3.frac (425071276112539830603301865061250632954300642205) (2894104571073613410065307312954667293206494606863) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2894104571073613410065307312954667293206494606863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2894104571073613410065307312954667293206494606863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (425071276112539830603301865061250632954300642205 : Int) * 2894104571073613410065307312954667293206494606863 = (425071276112539830603301865061250632954300642205 : Int) * 2894104571073613410065307312954667293206494606863 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH4)) = q11EdgeS001G019082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 3 2 q11EdgeS001G019082P04LogH4 q11EdgeS001G019082P04LogH3 q11EdgeS001G019082P04LogH4_exact hBridge32
theorem q11EdgeS001G019082P04LogH2_exact : hsum (q11EdgeS001G019082P04LogY ^ 2) 2 4 = q11EdgeS001G019082P04LogH2 := by
  have hBridge1 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt2 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge6 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge8 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogH2 = N3.frac (90901483210491069690406334397201605221447911092555393858135725102114784) (443070686767509110274244765736049772120432579108319475194889729011493045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P04LogH3 = N3.frac (425071276112539830603301865061250632954300642205) (2894104571073613410065307312954667293206494606863) := rfl
  have hInt19 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2894104571073613410065307312954667293206494606863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88614137353501822054848953147209954424086515821663895038977945802298609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7533522916606402962169 : Int) * (425071276112539830603301865061250632954300642205 : Int) * (88614137353501822054848953147209954424086515821663895038977945802298609 : Int) = (457469171397849527111476249998330159472279054178299763831555859963235 : Int) * 214331910351256983511801 * 2894104571073613410065307312954667293206494606863 := rfl
  have hBridge23 : ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH3) = N3.frac (457469171397849527111476249998330159472279054178299763831555859963235) (88614137353501822054848953147209954424086515821663895038977945802298609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88614137353501822054848953147209954424086515821663895038977945802298609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443070686767509110274244765736049772120432579108319475194889729011493045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88614137353501822054848953147209954424086515821663895038977945802298609 + (457469171397849527111476249998330159472279054178299763831555859963235 : Int) * 5) * (443070686767509110274244765736049772120432579108319475194889729011493045 : Int) = (90901483210491069690406334397201605221447911092555393858135725102114784 : Int) * 5 * 88614137353501822054848953147209954424086515821663895038977945802298609 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH3)) = N3.frac (90901483210491069690406334397201605221447911092555393858135725102114784) (443070686767509110274244765736049772120432579108319475194889729011493045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443070686767509110274244765736049772120432579108319475194889729011493045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443070686767509110274244765736049772120432579108319475194889729011493045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90901483210491069690406334397201605221447911092555393858135725102114784 : Int) * 443070686767509110274244765736049772120432579108319475194889729011493045 = (90901483210491069690406334397201605221447911092555393858135725102114784 : Int) * 443070686767509110274244765736049772120432579108319475194889729011493045 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH3)) = q11EdgeS001G019082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 2 3 q11EdgeS001G019082P04LogH3 q11EdgeS001G019082P04LogH2 q11EdgeS001G019082P04LogH3_exact hBridge32
theorem q11EdgeS001G019082P04LogH1_exact : hsum (q11EdgeS001G019082P04LogY ^ 2) 1 5 = q11EdgeS001G019082P04LogH1 := by
  have hBridge1 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt2 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge6 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge8 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogH1 = N3.frac (32339537312094288808456025718981445379844943083962957681202327860632028552071797742355309914511) (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P04LogH2 = N3.frac (90901483210491069690406334397201605221447911092555393858135725102114784) (443070686767509110274244765736049772120432579108319475194889729011493045) := rfl
  have hInt19 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (443070686767509110274244765736049772120432579108319475194889729011493045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7533522916606402962169 : Int) * (90901483210491069690406334397201605221447911092555393858135725102114784 : Int) * (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 : Int) = (684808406919746653810426550330261154147467301346664407127334082054350138388355239023847606496 : Int) * 214331910351256983511801 * 443070686767509110274244765736049772120432579108319475194889729011493045 := rfl
  have hBridge23 : ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH2) = N3.frac (684808406919746653810426550330261154147467301346664407127334082054350138388355239023847606496) (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 + (684808406919746653810426550330261154147467301346664407127334082054350138388355239023847606496 : Int) * 3) * (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 : Int) = (32339537312094288808456025718981445379844943083962957681202327860632028552071797742355309914511 : Int) * 3 * 94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH2)) = N3.frac (32339537312094288808456025718981445379844943083962957681202327860632028552071797742355309914511) (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32339537312094288808456025718981445379844943083962957681202327860632028552071797742355309914511 : Int) * 94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 = (32339537312094288808456025718981445379844943083962957681202327860632028552071797742355309914511 : Int) * 94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH2)) = q11EdgeS001G019082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 1 4 q11EdgeS001G019082P04LogH2 q11EdgeS001G019082P04LogH1 q11EdgeS001G019082P04LogH2_exact hBridge32
theorem q11EdgeS001G019082P04LogH0_exact : hsum (q11EdgeS001G019082P04LogY ^ 2) 0 6 = q11EdgeS001G019082P04LogH0 := by
  have hBridge1 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt2 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge6 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge8 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P04LogH0 = N3.frac (20597486199144749437400848632162073873458551351529915966341117481730708650951795592440002513705099069808455562905289404) (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P04LogH1 = N3.frac (32339537312094288808456025718981445379844943083962957681202327860632028552071797742355309914511) (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045) := rfl
  have hInt19 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7533522916606402962169 : Int) * (32339537312094288808456025718981445379844943083962957681202327860632028552071797742355309914511 : Int) * (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 : Int) = (243630645453110159912454681294707214399231799697637706642506306987968124524704766283842513268179926041121484557134359 : Int) * 214331910351256983511801 * 94964186715523626463936797505953552677092427347848879822224981335733035241050327509994386924045 := rfl
  have hBridge23 : ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH1) = N3.frac (243630645453110159912454681294707214399231799697637706642506306987968124524704766283842513268179926041121484557134359) (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 + (243630645453110159912454681294707214399231799697637706642506306987968124524704766283842513268179926041121484557134359 : Int) * 1) * (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 : Int) = (20597486199144749437400848632162073873458551351529915966341117481730708650951795592440002513705099069808455562905289404 : Int) * 1 * 20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH1)) = N3.frac (20597486199144749437400848632162073873458551351529915966341117481730708650951795592440002513705099069808455562905289404) (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20597486199144749437400848632162073873458551351529915966341117481730708650951795592440002513705099069808455562905289404 : Int) * 20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 = (20597486199144749437400848632162073873458551351529915966341117481730708650951795592440002513705099069808455562905289404 : Int) * 20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P04LogY ^ 2) * q11EdgeS001G019082P04LogH1)) = q11EdgeS001G019082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 0 5 q11EdgeS001G019082P04LogH1 q11EdgeS001G019082P04LogH0 q11EdgeS001G019082P04LogH1_exact hBridge32
theorem q11EdgeS001G019082P04LogP0_exact : (q11EdgeS001G019082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P04LogP0 := by
  have hBridge1 : q11EdgeS001G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P04LogP1_exact : (q11EdgeS001G019082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P04LogP1 := by
  have hBridge1 : q11EdgeS001G019082P04LogP1 = N3.frac (7533522916606402962169) (214331910351256983511801) := rfl
  have hBridge2 : q11EdgeS001G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt4 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge8 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge10 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7533522916606402962169 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 1 * 214331910351256983511801 := rfl
  have hBridge15 : (q11EdgeS001G019082P04LogP0 * (q11EdgeS001G019082P04LogY ^ 2)) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7533522916606402962169 : Int) * 214331910351256983511801 = (7533522916606402962169 : Int) * 214331910351256983511801 := rfl
  have hBridge19 : (q11EdgeS001G019082P04LogP0 * (q11EdgeS001G019082P04LogY ^ 2)) = q11EdgeS001G019082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 0 q11EdgeS001G019082P04LogP0 q11EdgeS001G019082P04LogP1 q11EdgeS001G019082P04LogP0_exact hBridge19
theorem q11EdgeS001G019082P04LogP2_exact : (q11EdgeS001G019082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P04LogP2 := by
  have hBridge1 : q11EdgeS001G019082P04LogP2 = N3.frac (56753967535033844280028609682135337645184561) (45938167794819260477227100205629639574706263601) := rfl
  have hBridge2 : q11EdgeS001G019082P04LogP1 = N3.frac (7533522916606402962169) (214331910351256983511801) := rfl
  have hBridge3 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt4 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge8 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge10 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge9.trans hBridge8
  have hInt11 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45938167794819260477227100205629639574706263601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7533522916606402962169 : Int) * (7533522916606402962169 : Int) * (45938167794819260477227100205629639574706263601 : Int) = (56753967535033844280028609682135337645184561 : Int) * 214331910351256983511801 * 214331910351256983511801 := rfl
  have hBridge15 : (q11EdgeS001G019082P04LogP1 * (q11EdgeS001G019082P04LogY ^ 2)) = N3.frac (56753967535033844280028609682135337645184561) (45938167794819260477227100205629639574706263601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45938167794819260477227100205629639574706263601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45938167794819260477227100205629639574706263601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56753967535033844280028609682135337645184561 : Int) * 45938167794819260477227100205629639574706263601 = (56753967535033844280028609682135337645184561 : Int) * 45938167794819260477227100205629639574706263601 := rfl
  have hBridge19 : (q11EdgeS001G019082P04LogP1 * (q11EdgeS001G019082P04LogY ^ 2)) = q11EdgeS001G019082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 1 q11EdgeS001G019082P04LogP1 q11EdgeS001G019082P04LogP2 q11EdgeS001G019082P04LogP1_exact hBridge19
theorem q11EdgeS001G019082P04LogP3_exact : (q11EdgeS001G019082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P04LogP3 := by
  have hBridge1 : q11EdgeS001G019082P04LogP3 = N3.frac (427557315033513272747258834631062868002708949612090770889105872809) (9846015261500202450538772571912217158231835091295988337664216200255401) := rfl
  have hBridge2 : q11EdgeS001G019082P04LogP2 = N3.frac (56753967535033844280028609682135337645184561) (45938167794819260477227100205629639574706263601) := rfl
  have hBridge3 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt4 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge8 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge10 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge9.trans hBridge8
  have hInt11 : (45938167794819260477227100205629639574706263601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9846015261500202450538772571912217158231835091295988337664216200255401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56753967535033844280028609682135337645184561 : Int) * (7533522916606402962169 : Int) * (9846015261500202450538772571912217158231835091295988337664216200255401 : Int) = (427557315033513272747258834631062868002708949612090770889105872809 : Int) * 45938167794819260477227100205629639574706263601 * 214331910351256983511801 := rfl
  have hBridge15 : (q11EdgeS001G019082P04LogP2 * (q11EdgeS001G019082P04LogY ^ 2)) = N3.frac (427557315033513272747258834631062868002708949612090770889105872809) (9846015261500202450538772571912217158231835091295988337664216200255401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9846015261500202450538772571912217158231835091295988337664216200255401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9846015261500202450538772571912217158231835091295988337664216200255401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (427557315033513272747258834631062868002708949612090770889105872809 : Int) * 9846015261500202450538772571912217158231835091295988337664216200255401 = (427557315033513272747258834631062868002708949612090770889105872809 : Int) * 9846015261500202450538772571912217158231835091295988337664216200255401 := rfl
  have hBridge19 : (q11EdgeS001G019082P04LogP2 * (q11EdgeS001G019082P04LogY ^ 2)) = q11EdgeS001G019082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 2 q11EdgeS001G019082P04LogP2 q11EdgeS001G019082P04LogP3 q11EdgeS001G019082P04LogP2_exact hBridge19
theorem q11EdgeS001G019082P04LogP4_exact : (q11EdgeS001G019082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P04LogP4 := by
  have hBridge1 : q11EdgeS001G019082P04LogP4 = N3.frac (3221012830967675570564979470977481899330322465398682488926323194521243306127231752762721) (2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201) := rfl
  have hBridge2 : q11EdgeS001G019082P04LogP3 = N3.frac (427557315033513272747258834631062868002708949612090770889105872809) (9846015261500202450538772571912217158231835091295988337664216200255401) := rfl
  have hBridge3 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt4 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge8 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge10 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge9.trans hBridge8
  have hInt11 : (9846015261500202450538772571912217158231835091295988337664216200255401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (427557315033513272747258834631062868002708949612090770889105872809 : Int) * (7533522916606402962169 : Int) * (2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201 : Int) = (3221012830967675570564979470977481899330322465398682488926323194521243306127231752762721 : Int) * 9846015261500202450538772571912217158231835091295988337664216200255401 * 214331910351256983511801 := rfl
  have hBridge15 : (q11EdgeS001G019082P04LogP3 * (q11EdgeS001G019082P04LogY ^ 2)) = N3.frac (3221012830967675570564979470977481899330322465398682488926323194521243306127231752762721) (2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3221012830967675570564979470977481899330322465398682488926323194521243306127231752762721 : Int) * 2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201 = (3221012830967675570564979470977481899330322465398682488926323194521243306127231752762721 : Int) * 2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201 := rfl
  have hBridge19 : (q11EdgeS001G019082P04LogP3 * (q11EdgeS001G019082P04LogY ^ 2)) = q11EdgeS001G019082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 3 q11EdgeS001G019082P04LogP3 q11EdgeS001G019082P04LogP4 q11EdgeS001G019082P04LogP3_exact hBridge19
theorem q11EdgeS001G019082P04LogP5_exact : (q11EdgeS001G019082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P04LogP5 := by
  have hBridge1 : q11EdgeS001G019082P04LogP5 = N3.frac (24265573976778250087987802872357597544675608936401079406954100090382944021076636353713121166485703863796501849) (452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001) := rfl
  have hBridge2 : q11EdgeS001G019082P04LogP4 = N3.frac (3221012830967675570564979470977481899330322465398682488926323194521243306127231752762721) (2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201) := rfl
  have hBridge3 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt4 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge8 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge10 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge9.trans hBridge8
  have hInt11 : (2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3221012830967675570564979470977481899330322465398682488926323194521243306127231752762721 : Int) * (7533522916606402962169 : Int) * (452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001 : Int) = (24265573976778250087987802872357597544675608936401079406954100090382944021076636353713121166485703863796501849 : Int) * 2110315260344969476976373277910078948379831718841086218271666251905178560912229500222097487201 * 214331910351256983511801 := rfl
  have hBridge15 : (q11EdgeS001G019082P04LogP4 * (q11EdgeS001G019082P04LogY ^ 2)) = N3.frac (24265573976778250087987802872357597544675608936401079406954100090382944021076636353713121166485703863796501849) (452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24265573976778250087987802872357597544675608936401079406954100090382944021076636353713121166485703863796501849 : Int) * 452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001 = (24265573976778250087987802872357597544675608936401079406954100090382944021076636353713121166485703863796501849 : Int) * 452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001 := rfl
  have hBridge19 : (q11EdgeS001G019082P04LogP4 * (q11EdgeS001G019082P04LogY ^ 2)) = q11EdgeS001G019082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 4 q11EdgeS001G019082P04LogP4 q11EdgeS001G019082P04LogP5 q11EdgeS001G019082P04LogP4_exact hBridge19
theorem q11EdgeS001G019082P04LogP6_exact : (q11EdgeS001G019082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P04LogP6 := by
  have hBridge1 : q11EdgeS001G019082P04LogP6 = N3.frac (182805257638666914826484461340004672596058727468355568852661864873683532110953954846832260251055169161700032870874998923453685550481) (96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801) := rfl
  have hBridge2 : q11EdgeS001G019082P04LogP5 = N3.frac (24265573976778250087987802872357597544675608936401079406954100090382944021076636353713121166485703863796501849) (452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001) := rfl
  have hBridge3 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hInt4 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge8 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge10 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge9.trans hBridge8
  have hInt11 : (452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24265573976778250087987802872357597544675608936401079406954100090382944021076636353713121166485703863796501849 : Int) * (7533522916606402962169 : Int) * (96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801 : Int) = (182805257638666914826484461340004672596058727468355568852661864873683532110953954846832260251055169161700032870874998923453685550481 : Int) * 452307901193147539499742087797052592423540434485161739104413581660949789476157573914581333343042647639274090629959001 * 214331910351256983511801 := rfl
  have hBridge15 : (q11EdgeS001G019082P04LogP5 * (q11EdgeS001G019082P04LogY ^ 2)) = N3.frac (182805257638666914826484461340004672596058727468355568852661864873683532110953954846832260251055169161700032870874998923453685550481) (96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182805257638666914826484461340004672596058727468355568852661864873683532110953954846832260251055169161700032870874998923453685550481 : Int) * 96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801 = (182805257638666914826484461340004672596058727468355568852661864873683532110953954846832260251055169161700032870874998923453685550481 : Int) * 96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801 := rfl
  have hBridge19 : (q11EdgeS001G019082P04LogP5 * (q11EdgeS001G019082P04LogY ^ 2)) = q11EdgeS001G019082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04LogY ^ 2) 5 q11EdgeS001G019082P04LogP5 q11EdgeS001G019082P04LogP6 q11EdgeS001G019082P04LogP5_exact hBridge19
def q11EdgeS001G019082P04LogPositive : QI := ⟨((1107038416583 : Rat) / 1099511627776), ((1107038418197 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082P04LogPositive_exact : logPos q11EdgeS001G019082P04LogArgument q11EdgeS001G019082P04LogK = q11EdgeS001G019082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P04LogArgument q11EdgeS001G019082P04LogK q11EdgeS001G019082P04LogDown q11EdgeS001G019082P04LogUp q11EdgeS001G019082P04LogY q11EdgeS001G019082P04LogH0 q11EdgeS001G019082P04LogP6 q11EdgeS001G019082P04LogPositive
    q11EdgeS001G019082P04LogDown_exact q11EdgeS001G019082P04LogUp_exact q11EdgeS001G019082P04LogY_exact q11EdgeS001G019082P04LogH0_exact q11EdgeS001G019082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P04LogDown = N3.frac (188082037707) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G019082P04LogUp = N3.frac (752328150829) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P04LogY = N3.frac (-86795869237) (462959944651) := rfl
  have hBridge7 : q11EdgeS001G019082P04LogH0 = N3.frac (20597486199144749437400848632162073873458551351529915966341117481730708650951795592440002513705099069808455562905289404) (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045) := rfl
  have hBridge8 : q11EdgeS001G019082P04LogP6 = N3.frac (182805257638666914826484461340004672596058727468355568852661864873683532110953954846832260251055169161700032870874998923453685550481) (96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (188082037707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188082037706 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (462959944651 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462959944650 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86795869237 : Int) * 1 < (0 : Int) * 462959944651 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86795869236 rfl
  have hBridge16 : q11EdgeS001G019082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082P04LogY) = N3.frac (86795869237) (462959944651) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86795869237) (462959944651))
  have hInt18 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86795869237 : Int) * (20597486199144749437400848632162073873458551351529915966341117481730708650951795592440002513705099069808455562905289404 : Int) * (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 : Int) = (-1787776718751879813403773375029969676511442508046840206108142126280753324515356725831775403947499079243225043674852726925225664748 : Int) * 462959944651 * 20353855553691639277488393950867366659059319551832278259698611174742740526427090826156160000436919143767334078348155045 := rfl
  have hBridge22 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0) = N3.frac (-1787776718751879813403773375029969676511442508046840206108142126280753324515356725831775403947499079243225043674852726925225664748) (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1787776718751879813403773375029969676511442508046840206108142126280753324515356725831775403947499079243225043674852726925225664748 : Int) * (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 : Int) = (-3575553437503759626807546750059939353022885016093680412216284252561506649030713451663550807894998158486450087349705453850451329496 : Int) * 1 * 9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) = N3.frac (-3575553437503759626807546750059939353022885016093680412216284252561506649030713451663550807894998158486450087349705453850451329496) (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44881196526833180022490413974161081766938332988571025320086261351550611424999001866036846357066775324340088304464994181026959825388410301977686310835451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86795869237 : Int) * (182805257638666914826484461340004672596058727468355568852661864873683532110953954846832260251055169161700032870874998923453685550481 : Int) * (44881196526833180022490413974161081766938332988571025320086261351550611424999001866036846357066775324340088304464994181026959825388410301977686310835451 : Int) = (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997 : Int) * 462959944651 * 96944016529694900044438907322036813405810260469075367251898141042122040706350079751614417075283277225233712294638275395197996963457629670801 := rfl
  have hBridge32 : ((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) = N3.frac (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997) (44881196526833180022490413974161081766938332988571025320086261351550611424999001866036846357066775324340088304464994181026959825388410301977686310835451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (462959944651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86795869237 : Int) * (-86795869237 : Int) * (214331910351256983511801 : Int) = (7533522916606402962169 : Int) * 462959944651 * 462959944651 := rfl
  have hBridge37 : (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) = N3.frac (7533522916606402962169) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082P04LogY ^ 2) = (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogY) := pow_two q11EdgeS001G019082P04LogY
  have hBridge39 : (q11EdgeS001G019082P04LogY ^ 2) = N3.frac (7533522916606402962169) (214331910351256983511801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214331910351256983511801 - (7533522916606402962169 : Int) * 1) * (214331910351256983511801 : Int) = (206798387434650580549632 : Int) * 1 * 214331910351256983511801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2)) = N3.frac (206798387434650580549632) (214331910351256983511801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (44881196526833180022490413974161081766938332988571025320086261351550611424999001866036846357066775324340088304464994181026959825388410301977686310835451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214331910351256983511801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (43303673506553570310598683895310440711494976825218300796677627814516857480539377746223289911492962592123011292855836488560005550438150481650124882706432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (206798387434650580549632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997 : Int) * 214331910351256983511801 * (43303673506553570310598683895310440711494976825218300796677627814516857480539377746223289911492962592123011292855836488560005550438150481650124882706432 : Int) = (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997 : Int) * 44881196526833180022490413974161081766938332988571025320086261351550611424999001866036846357066775324340088304464994181026959825388410301977686310835451 * (206798387434650580549632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))) = N3.frac (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997) (43303673506553570310598683895310440711494976825218300796677627814516857480539377746223289911492962592123011292855836488560005550438150481650124882706432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43303673506553570310598683895310440711494976825218300796677627814516857480539377746223289911492962592123011292855836488560005550438150481650124882706432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997 : Int) * (21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216 : Int) = (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997 : Int) * 1 * 43303673506553570310598683895310440711494976825218300796677627814516857480539377746223289911492962592123011292855836488560005550438150481650124882706432 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2)))) = N3.frac (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997) (21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G019082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G019082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G019082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((752328150829 : Int) * 274877906944 - (188082037707 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G019082P04LogUp - q11EdgeS001G019082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752328150828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188082037707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (752328150828 : Int) = (1 : Int) * 1099511627776 * (188082037707 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082P04LogUp - q11EdgeS001G019082P04LogDown) / q11EdgeS001G019082P04LogDown) = N3.frac (1) (752328150828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3575553437503759626807546750059939353022885016093680412216284252561506649030713451663550807894998158486450087349705453850451329496 : Int) * 21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216 - (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997 : Int) * 9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295) * (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) = (-123236447748367647677088115393172722099042977944215736486894240348890670387177449341367556580645812352812479765800676630886179504527950383635440712385867 : Int) * 9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 * 21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) = N3.frac (-123236447748367647677088115393172722099042977944215736486894240348890670387177449341367556580645812352812479765800676630886179504527950383635440712385867) (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-123236447748367647677088115393172722099042977944215736486894240348890670387177449341367556580645812352812479765800676630886179504527950383635440712385867 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240) * (30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 : Int) = (31185230277631041233688180636008134716128803921346269716530810594981923167448737889234597504509525241447465404647051847216612871069592715130411147554668998974090431141 : Int) * 324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) + ((q11EdgeS001G019082P04LogK : Rat) * L2.lo)) = N3.frac (31185230277631041233688180636008134716128803921346269716530810594981923167448737889234597504509525241447465404647051847216612871069592715130411147554668998974090431141) (30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3575553437503759626807546750059939353022885016093680412216284252561506649030713451663550807894998158486450087349705453850451329496 : Int) * 21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216 + (15866741237841828934277761850879427359616510630916010009556389342952799375622650040213655224423737253831830961679068112332601863465265238452997 : Int) * 9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295) * (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) = (-123236447272365410541833247364839866572660157155720417559413940062198990098593468072688055374236155620100362150845747780514136134549894479677483558795957 : Int) * 9423019840571530278627484493788439281920225367441993668745299633400469243278740571664205696884976222615487296533887957141166414295 * 21651836753276785155299341947655220355747488412609150398338813907258428740269688873111644955746481296061505646427918244280002775219075240825062441353216 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) = N3.frac (-123236447272365410541833247364839866572660157155720417559413940062198990098593468072688055374236155620100362150845747780514136134549894479677483558795957) (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752328150828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-123236447272365410541833247364839866572660157155720417559413940062198990098593468072688055374236155620100362150845747780514136134549894479677483558795957 : Int) * 752328150828 + (1 : Int) * 324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240) * (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) = (-123236447271933713880021899562222492560206093562560640577716735305033122159615592822864737416184250470639691623380455689615826769945632512694117031901877 : Int) * 324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 * 752328150828 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) + ((q11EdgeS001G019082P04LogUp - q11EdgeS001G019082P04LogDown) / q11EdgeS001G019082P04LogDown)) = N3.frac (-123236447271933713880021899562222492560206093562560640577716735305033122159615592822864737416184250470639691623380455689615826769945632512694117031901877) (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-123236447271933713880021899562222492560206093562560640577716735305033122159615592822864737416184250470639691623380455689615826769945632512694117031901877 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240) * (30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 : Int) = (31185230323067321846415896217286795785378516354215680471673969478671405163938455461992373004489464945232993348362396789324023102085289757430609107811299158087473902939 : Int) * 324777551299151777329490129214828305336212326189137255975082208608876431104045333096674674336197219440922584696418773664200041628286128612375936620298240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) + ((q11EdgeS001G019082P04LogUp - q11EdgeS001G019082P04LogDown) / q11EdgeS001G019082P04LogDown)) + ((q11EdgeS001G019082P04LogK : Rat) * L2.hi)) = N3.frac (31185230323067321846415896217286795785378516354215680471673969478671405163938455461992373004489464945232993348362396789324023102085289757430609107811299158087473902939) (30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107038416583 : Int) * 30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 ≤ (31185230277631041233688180636008134716128803921346269716530810594981923167448737889234597504509525241447465404647051847216612871069592715130411147554668998974090431141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5413526049552546133038864799645075885830907428193137836730753524723025578872902727424080596632423192021516556327612060425158744890800227128548018886643992866550972416 rfl
  have hInt115 : (31185230277631041233688180636008134716128803921346269716530810594981923167448737889234597504509525241447465404647051847216612871069592715130411147554668998974090431141 : Int) * 1099511627776 < ((1107038416583 : Int)+1) * 30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25559674872378890150977756715135760728416636497009923836918291333148643342029858073574099252629549182028870320390792105243332773920056459690141005113356007133449027583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) + ((q11EdgeS001G019082P04LogK : Rat) * L2.lo))) = N3.frac (1107038416583) 1099511627776 := root129_rdn_cert (1107038416583 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107038418197 : Int)-1) * 30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 < (31185230323067321846415896217286795785378516354215680471673969478671405163938455461992373004489464945232993348362396789324023102085289757430609107811299158087473902939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3359295561507042255887025162707593188693501901070646356838804268376742632133184061075742792628082434740510895388799773013595689738350917385533250056786016379720433663 rfl
  have hInt119 : (31185230323067321846415896217286795785378516354215680471673969478671405163938455461992373004489464945232993348362396789324023102085289757430609107811299158087473902939 : Int) * 1099511627776 ≤ (1107038418197 : Int) * 30973200921931436284016621514780836614247543925203061673649044857871668920902760800998179849261972374050386876718404165668491518810856686818689024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27613905360424394028129596352073243425554042024132415316810240589494926288769576739922437056633889939309875981329604392654895829072505769433155773943213983620279566336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) + ((q11EdgeS001G019082P04LogUp - q11EdgeS001G019082P04LogDown) / q11EdgeS001G019082P04LogDown)) + ((q11EdgeS001G019082P04LogK : Rat) * L2.hi))) = N3.frac (1107038418197) 1099511627776 := root129_rup_cert (1107038418197 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082P04LogPositive.lo = N3.frac (1107038416583) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G019082P04LogPositive.hi = N3.frac (1107038418197) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107038416583 : Int) * 1099511627776 = (1107038416583 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) + ((q11EdgeS001G019082P04LogK : Rat) * L2.lo))) = q11EdgeS001G019082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107038418197 : Int) * 1099511627776 = (1107038418197 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082P04LogY * q11EdgeS001G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P04LogY) * q11EdgeS001G019082P04LogP6) / ((1 : Rat) - (q11EdgeS001G019082P04LogY ^ 2))))) + ((q11EdgeS001G019082P04LogUp - q11EdgeS001G019082P04LogDown) / q11EdgeS001G019082P04LogDown)) + ((q11EdgeS001G019082P04LogK : Rat) * L2.hi))) = q11EdgeS001G019082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082P04LogValue : QI := ⟨((1107038416583 : Rat) / 1099511627776), ((1107038418197 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082P04LogValue_exact : logI q11EdgeS001G019082P04LogArgument = q11EdgeS001G019082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P04LogArgument q11EdgeS001G019082P04LogK q11EdgeS001G019082P04LogPositive q11EdgeS001G019082P04LogValue q11EdgeS001G019082P04LogK_exact q11EdgeS001G019082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P04LogArgument = N3.frac (268396658987591787029319825775322125045961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (268396658987591787029319825775322125045961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268396658987591787029319825775322125045960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P04LogPositive.lo = N3.frac (1107038416583) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G019082P04LogPositive.hi = N3.frac (1107038418197) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G019082P04LogValue.lo = N3.frac (1107038416583) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G019082P04LogValue.hi = N3.frac (1107038418197) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1107038416583 : Int) * 1099511627776 = (1107038416583 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G019082P04LogPositive.lo = q11EdgeS001G019082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107038418197 : Int) * 1099511627776 = (1107038418197 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G019082P04LogPositive.hi = q11EdgeS001G019082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P04AtanMagnitude : Rat := ((517038313504174621219 : Rat) / 32680902012500000000)
def q11EdgeS001G019082P04AtanReduced : Rat := ((32680902012500000000 : Rat) / 517038313504174621219)
def q11EdgeS001G019082P04AtanRatio : Rat := ((32680902012500000000 : Rat) / 517038313504174621219)
def q11EdgeS001G019082P04AtanDown : Rat := ((69497812503 : Rat) / 1099511627776)
def q11EdgeS001G019082P04AtanUp : Rat := ((8687226563 : Rat) / 137438953472)
def q11EdgeS001G019082P04AtanIndex : Nat := 0
theorem q11EdgeS001G019082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P04AtanArgument = q11EdgeS001G019082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P04AtanArgument = N3.frac (517038313504174621219) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (517038313504174621219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517038313504174621219 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P04AtanMagnitude = N3.frac (517038313504174621219) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517038313504174621219 : Int) * 32680902012500000000 = (517038313504174621219 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082P04AtanArgument = q11EdgeS001G019082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P04AtanMagnitude = q11EdgeS001G019082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P04AtanMagnitude = N3.frac (517038313504174621219) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (517038313504174621219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484357411491674621218 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (517038313504174621219 : Int) = (32680902012500000000 : Int) * 1 * (517038313504174621219 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P04AtanMagnitude) = N3.frac (32680902012500000000) (517038313504174621219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P04AtanReduced = N3.frac (32680902012500000000) (517038313504174621219) := rfl
  have hInt14 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 517038313504174621219 = (32680902012500000000 : Int) * 517038313504174621219 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P04AtanMagnitude) = q11EdgeS001G019082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P04AtanIndex_exact : atIdx q11EdgeS001G019082P04AtanReduced = q11EdgeS001G019082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P04AtanReduced = N3.frac (32680902012500000000) (517038313504174621219) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (517038313504174621219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517038313504174621218 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 517038313504174621219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255591097404174621218 rfl
  have hBridge13 : q11EdgeS001G019082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P04AtanIndex]
theorem q11EdgeS001G019082P04AtanRatio_exact : (q11EdgeS001G019082P04AtanReduced - (q11EdgeS001G019082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P04AtanReduced * ((q11EdgeS001G019082P04AtanIndex : Rat) / 4)) = q11EdgeS001G019082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P04AtanReduced = N3.frac (32680902012500000000) (517038313504174621219) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 517038313504174621219) * (517038313504174621219 : Int) = (32680902012500000000 : Int) * 517038313504174621219 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P04AtanReduced - ((q11EdgeS001G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (517038313504174621219) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 517038313504174621219 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P04AtanReduced * ((q11EdgeS001G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P04AtanReduced * ((q11EdgeS001G019082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (517038313504174621219 : Int) = (32680902012500000000 : Int) * 517038313504174621219 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P04AtanReduced - ((q11EdgeS001G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P04AtanReduced * ((q11EdgeS001G019082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (517038313504174621219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P04AtanRatio = N3.frac (32680902012500000000) (517038313504174621219) := rfl
  have hInt35 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (517038313504174621219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 517038313504174621219 = (32680902012500000000 : Int) * 517038313504174621219 := rfl
  have hBridge38 : ((q11EdgeS001G019082P04AtanReduced - ((q11EdgeS001G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P04AtanReduced * ((q11EdgeS001G019082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P04AtanDown_exact : rdn q11EdgeS001G019082P04AtanRatio = q11EdgeS001G019082P04AtanDown := by
  have hBridge1 : q11EdgeS001G019082P04AtanRatio = N3.frac (32680902012500000000) (517038313504174621219) := rfl
  have hInt2 : 0 < (517038313504174621219 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69497812503 : Int) * 517038313504174621219 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171368565950892698843 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((69497812503 : Int)+1) * 517038313504174621219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345669747553281922375 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P04AtanRatio) = N3.frac (69497812503) 1099511627776 := root129_rdn_cert (69497812503 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69497812503 : Int) * 1099511627776 = (69497812503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P04AtanRatio) = q11EdgeS001G019082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P04AtanUp_exact : rup q11EdgeS001G019082P04AtanRatio = q11EdgeS001G019082P04AtanUp := by
  have hBridge1 : q11EdgeS001G019082P04AtanRatio = N3.frac (32680902012500000000) (517038313504174621219) := rfl
  have hInt2 : 0 < (517038313504174621219 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69497812504 : Int)-1) * 517038313504174621219 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171368565950892698842 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (69497812504 : Int) * 517038313504174621219 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345669747553281922376 rfl
  have hBridge5 : (rup q11EdgeS001G019082P04AtanRatio) = N3.frac (69497812504) 1099511627776 := root129_rup_cert (69497812504 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P04AtanUp = N3.frac (8687226563) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69497812504 : Int) * 137438953472 = (8687226563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P04AtanRatio) = q11EdgeS001G019082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P04AtanH0 : Rat := ((141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571 : Rat) / (55 * 2 ^ 400))
def q11EdgeS001G019082P04AtanH1 : Rat := ((117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703 : Rat) / (165 * 2 ^ 320))
def q11EdgeS001G019082P04AtanH2 : Rat := ((19380026130059786496640502173324035231929060663129543282234706533568099851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G019082P04AtanH3 : Rat := ((16026725023781751778086548561756509106069894347751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G019082P04AtanH4 : Rat := ((13254714502276601633642855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P04AtanP1 : Rat := ((4829945942702143125009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082P04AtanP2 : Rat := ((23328377809424894039173841494953404201250081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082P04AtanP3 : Rat := ((112674803750454476414787889714845625632787399581829743417654375729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082P04AtanP4 : Rat := ((544213211219267817830459376192834222065802840240810123988705679068283332953043102506561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082P04AtanP5 : Rat := ((2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082P04AtanP6 : Rat := ((12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082P04AtanH6_exact : hsum (-q11EdgeS001G019082P04AtanDown ^ 2) 6 0 = q11EdgeS001G019082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge8 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (-4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P04AtanH5_exact : hsum (-q11EdgeS001G019082P04AtanDown ^ 2) 5 1 = q11EdgeS001G019082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge8 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (-4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4829945942702143125009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH6)) = q11EdgeS001G019082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P04AtanDown ^ 2) 5 0 q11EdgeS001G019082P04AtanH6 q11EdgeS001G019082P04AtanH5 q11EdgeS001G019082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b2929a56b8b71343 : q11EdgeS001G019082P04AtanH4 = N3.frac (13254714502276601633642855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanH4_exact : hsum (-q11EdgeS001G019082P04AtanDown ^ 2) 4 2 = q11EdgeS001G019082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge8 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (-4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P04AtanH4 = N3.frac (13254714502276601633642855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2929a56b8b71343
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4829945942702143125009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4829945942702143125009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH5) = N3.frac (-4829945942702143125009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4829945942702143125009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254714502276601633642855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH5)) = N3.frac (13254714502276601633642855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254714502276601633642855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254714502276601633642855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH5)) = q11EdgeS001G019082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P04AtanDown ^ 2) 4 1 q11EdgeS001G019082P04AtanH5 q11EdgeS001G019082P04AtanH4 q11EdgeS001G019082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9419f31ee6658075 : q11EdgeS001G019082P04AtanH3 = N3.frac (16026725023781751778086548561756509106069894347751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanH3_exact : hsum (-q11EdgeS001G019082P04AtanDown ^ 2) 3 3 = q11EdgeS001G019082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge8 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (-4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P04AtanH3 = N3.frac (16026725023781751778086548561756509106069894347751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9419f31ee6658075
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P04AtanH4 = N3.frac (13254714502276601633642855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2929a56b8b71343
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4829945942702143125009 : Int) * (13254714502276601633642855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7113283836882903164854942588943444306480517855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH4) = N3.frac (-7113283836882903164854942588943444306480517855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7113283836882903164854942588943444306480517855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16026725023781751778086548561756509106069894347751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH4)) = N3.frac (16026725023781751778086548561756509106069894347751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16026725023781751778086548561756509106069894347751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16026725023781751778086548561756509106069894347751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH4)) = q11EdgeS001G019082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P04AtanDown ^ 2) 3 2 q11EdgeS001G019082P04AtanH4 q11EdgeS001G019082P04AtanH3 q11EdgeS001G019082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d4738cb45acff2b9 : q11EdgeS001G019082P04AtanH2 = N3.frac (19380026130059786496640502173324035231929060663129543282234706533568099851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanH2_exact : hsum (-q11EdgeS001G019082P04AtanDown ^ 2) 2 4 = q11EdgeS001G019082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge8 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (-4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P04AtanH2 = N3.frac (19380026130059786496640502173324035231929060663129543282234706533568099851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4738cb45acff2b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P04AtanH3 = N3.frac (16026725023781751778086548561756509106069894347751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9419f31ee6658075
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4829945942702143125009 : Int) * (16026725023781751778086548561756509106069894347751 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-11058316500488225755154066969613688434652440500453051420592336130143537 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH3) = N3.frac (-11058316500488225755154066969613688434652440500453051420592336130143537) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-11058316500488225755154066969613688434652440500453051420592336130143537 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19380026130059786496640502173324035231929060663129543282234706533568099851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH3)) = N3.frac (19380026130059786496640502173324035231929060663129543282234706533568099851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19380026130059786496640502173324035231929060663129543282234706533568099851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19380026130059786496640502173324035231929060663129543282234706533568099851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH3)) = q11EdgeS001G019082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P04AtanDown ^ 2) 2 3 q11EdgeS001G019082P04AtanH3 q11EdgeS001G019082P04AtanH2 q11EdgeS001G019082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_909546f969877fae : q11EdgeS001G019082P04AtanH1 = N3.frac (117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanH1_exact : hsum (-q11EdgeS001G019082P04AtanDown ^ 2) 1 5 = q11EdgeS001G019082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge8 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (-4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P04AtanH1 = N3.frac (117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_909546f969877fae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P04AtanH2 = N3.frac (19380026130059786496640502173324035231929060663129543282234706533568099851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d4738cb45acff2b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-4829945942702143125009 : Int) * (19380026130059786496640502173324035231929060663129543282234706533568099851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-93604478576343782116551445267643106895537589636671053345754592859347330374465790030495287273659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH2) = N3.frac (-93604478576343782116551445267643106895537589636671053345754592859347330374465790030495287273659) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-93604478576343782116551445267643106895537589636671053345754592859347330374465790030495287273659 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH2)) = N3.frac (117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH2)) = q11EdgeS001G019082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P04AtanDown ^ 2) 1 4 q11EdgeS001G019082P04AtanH2 q11EdgeS001G019082P04AtanH1 q11EdgeS001G019082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0895495d86222fc9 : q11EdgeS001G019082P04AtanH0 = N3.frac (141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanH0_exact : hsum (-q11EdgeS001G019082P04AtanDown ^ 2) 0 6 = q11EdgeS001G019082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge8 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (-4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P04AtanH0 = N3.frac (141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0895495d86222fc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P04AtanH1 = N3.frac (117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_909546f969877fae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-4829945942702143125009 : Int) * (117198473539921023185376539503522436982462135960705889187050024651644042926811832881171428919690703 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-188687430588342007797434025483825972055583766672692305734987004993517825201914816710708904776502107369431591032714697109 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH1) = N3.frac (-188687430588342007797434025483825972055583766672692305734987004993517825201914816710708904776502107369431591032714697109) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-188687430588342007797434025483825972055583766672692305734987004993517825201914816710708904776502107369431591032714697109 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH1)) = N3.frac (141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P04AtanDown ^ 2)) * q11EdgeS001G019082P04AtanH1)) = q11EdgeS001G019082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P04AtanDown ^ 2) 0 5 q11EdgeS001G019082P04AtanH1 q11EdgeS001G019082P04AtanH0 q11EdgeS001G019082P04AtanH1_exact hBridge33
theorem q11EdgeS001G019082P04AtanP0_exact : (q11EdgeS001G019082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69cd0ce866ad6033 : q11EdgeS001G019082P04AtanP1 = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanP1_exact : (q11EdgeS001G019082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P04AtanP1 = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69cd0ce866ad6033
  have hBridge2 : q11EdgeS001G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge10 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4829945942702143125009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P04AtanP0 * (q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4829945942702143125009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4829945942702143125009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P04AtanP0 * (q11EdgeS001G019082P04AtanDown ^ 2)) = q11EdgeS001G019082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04AtanDown ^ 2) 0 q11EdgeS001G019082P04AtanP0 q11EdgeS001G019082P04AtanP1 q11EdgeS001G019082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4baa53b5ebdc8bcb : q11EdgeS001G019082P04AtanP2 = N3.frac (23328377809424894039173841494953404201250081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanP2_exact : (q11EdgeS001G019082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P04AtanP2 = N3.frac (23328377809424894039173841494953404201250081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4baa53b5ebdc8bcb
  have hBridge2 : q11EdgeS001G019082P04AtanP1 = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69cd0ce866ad6033
  have hBridge3 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge10 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4829945942702143125009 : Int) * (4829945942702143125009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23328377809424894039173841494953404201250081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P04AtanP1 * (q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (23328377809424894039173841494953404201250081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23328377809424894039173841494953404201250081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23328377809424894039173841494953404201250081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P04AtanP1 * (q11EdgeS001G019082P04AtanDown ^ 2)) = q11EdgeS001G019082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04AtanDown ^ 2) 1 q11EdgeS001G019082P04AtanP1 q11EdgeS001G019082P04AtanP2 q11EdgeS001G019082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f926eb71b0f10366 : q11EdgeS001G019082P04AtanP3 = N3.frac (112674803750454476414787889714845625632787399581829743417654375729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanP3_exact : (q11EdgeS001G019082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P04AtanP3 = N3.frac (112674803750454476414787889714845625632787399581829743417654375729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f926eb71b0f10366
  have hBridge2 : q11EdgeS001G019082P04AtanP2 = N3.frac (23328377809424894039173841494953404201250081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4baa53b5ebdc8bcb
  have hBridge3 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge10 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23328377809424894039173841494953404201250081 : Int) * (4829945942702143125009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (112674803750454476414787889714845625632787399581829743417654375729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P04AtanP2 * (q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (112674803750454476414787889714845625632787399581829743417654375729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112674803750454476414787889714845625632787399581829743417654375729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (112674803750454476414787889714845625632787399581829743417654375729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P04AtanP2 * (q11EdgeS001G019082P04AtanDown ^ 2)) = q11EdgeS001G019082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04AtanDown ^ 2) 2 q11EdgeS001G019082P04AtanP2 q11EdgeS001G019082P04AtanP3 q11EdgeS001G019082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5bb70f87f99ba82f : q11EdgeS001G019082P04AtanP4 = N3.frac (544213211219267817830459376192834222065802840240810123988705679068283332953043102506561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanP4_exact : (q11EdgeS001G019082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P04AtanP4 = N3.frac (544213211219267817830459376192834222065802840240810123988705679068283332953043102506561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bb70f87f99ba82f
  have hBridge2 : q11EdgeS001G019082P04AtanP3 = N3.frac (112674803750454476414787889714845625632787399581829743417654375729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f926eb71b0f10366
  have hBridge3 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge10 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112674803750454476414787889714845625632787399581829743417654375729 : Int) * (4829945942702143125009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (544213211219267817830459376192834222065802840240810123988705679068283332953043102506561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P04AtanP3 * (q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (544213211219267817830459376192834222065802840240810123988705679068283332953043102506561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (544213211219267817830459376192834222065802840240810123988705679068283332953043102506561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (544213211219267817830459376192834222065802840240810123988705679068283332953043102506561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P04AtanP3 * (q11EdgeS001G019082P04AtanDown ^ 2)) = q11EdgeS001G019082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04AtanDown ^ 2) 3 q11EdgeS001G019082P04AtanP3 q11EdgeS001G019082P04AtanP4 q11EdgeS001G019082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9827acdb32202eee : q11EdgeS001G019082P04AtanP5 = N3.frac (2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanP5_exact : (q11EdgeS001G019082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P04AtanP5 = N3.frac (2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9827acdb32202eee
  have hBridge2 : q11EdgeS001G019082P04AtanP4 = N3.frac (544213211219267817830459376192834222065802840240810123988705679068283332953043102506561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bb70f87f99ba82f
  have hBridge3 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge10 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (544213211219267817830459376192834222065802840240810123988705679068283332953043102506561 : Int) * (4829945942702143125009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P04AtanP4 * (q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P04AtanP4 * (q11EdgeS001G019082P04AtanDown ^ 2)) = q11EdgeS001G019082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04AtanDown ^ 2) 4 q11EdgeS001G019082P04AtanP4 q11EdgeS001G019082P04AtanP5 q11EdgeS001G019082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4bb657f2be1eaf7c : q11EdgeS001G019082P04AtanP6 = N3.frac (12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanP6_exact : (q11EdgeS001G019082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P04AtanP6 = N3.frac (12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4bb657f2be1eaf7c
  have hBridge2 : q11EdgeS001G019082P04AtanP5 = N3.frac (2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9827acdb32202eee
  have hBridge3 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69497812503 : Int) * (69497812503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4829945942702143125009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P04AtanDown ^ 2) = (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanDown) := pow_two q11EdgeS001G019082P04AtanDown
  have hBridge10 : (q11EdgeS001G019082P04AtanDown ^ 2) = N3.frac (4829945942702143125009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2628520391493407033738102192762813937291512642867137431030916246999443986224935308399334042575691461465684049 : Int) * (4829945942702143125009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P04AtanP5 * (q11EdgeS001G019082P04AtanDown ^ 2)) = N3.frac (12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P04AtanP5 * (q11EdgeS001G019082P04AtanDown ^ 2)) = q11EdgeS001G019082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P04AtanDown ^ 2) 5 q11EdgeS001G019082P04AtanP5 q11EdgeS001G019082P04AtanP6 q11EdgeS001G019082P04AtanP5_exact hBridge19
def q11EdgeS001G019082P04AtanSeries : QI := ⟨((154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Rat) / (715 * 2 ^ 520)), ((154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G019082P04AtanShifted : QI := ⟨((154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Rat) / (715 * 2 ^ 520)), ((154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G019082P04AtanPositive : QI := ⟨((70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739 : Rat) / (13637542724609375 * 2 ^ 520)), ((70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G019082P04AtanValue : QI := ⟨((1657703345867 : Rat) / 1099511627776), ((1657703345869 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c1845d70328fd05f : q11EdgeS001G019082P04AtanSeries.lo = N3.frac (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e176af3f3167ad84 : q11EdgeS001G019082P04AtanSeries.hi = N3.frac (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanSeries_exact : atser q11EdgeS001G019082P04AtanRatio = q11EdgeS001G019082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P04AtanRatio q11EdgeS001G019082P04AtanDown q11EdgeS001G019082P04AtanUp q11EdgeS001G019082P04AtanH0 q11EdgeS001G019082P04AtanP6 q11EdgeS001G019082P04AtanSeries
    q11EdgeS001G019082P04AtanDown_exact q11EdgeS001G019082P04AtanUp_exact q11EdgeS001G019082P04AtanH0_exact q11EdgeS001G019082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P04AtanDown = N3.frac (69497812503) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082P04AtanUp = N3.frac (8687226563) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G019082P04AtanH0 = N3.frac (141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0895495d86222fc9
  have hBridge7 : q11EdgeS001G019082P04AtanP6 = N3.frac (12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4bb657f2be1eaf7c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (69497812503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69497812503 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (69497812503 : Int) * (141835055864191630423278120434681827116078234838934600899951277604742101385724350887919785525631078621605242867468397438571 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (9857226118802120562818853340591770479374666381515479297623948952809669505775287418850030822164282002793972853685096763463692818253213 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanH0) = N3.frac (9857226118802120562818853340591770479374666381515479297623948952809669505775287418850030822164282002793972853685096763463692818253213) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69497812503 : Int) * (12695611400203430144190664691805347113421661441916107728639443253151157899684169911989310000679287772498803102894192859580704281441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (882317220702287284218421069434030294261410901669030279980533230497807535629597723460627078167551944248702337836855232002661193348275960656823 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanP6) = N3.frac (882317220702287284218421069434030294261410901669030279980533230497807535629597723460627078167551944248702337836855232002661193348275960656823) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (882317220702287284218421069434030294261410901669030279980533230497807535629597723460627078167551944248702337836855232002661193348275960656823 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (882317220702287284218421069434030294261410901669030279980533230497807535629597723460627078167551944248702337836855232002661193348275960656823 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanP6) / (13 : Rat)) = N3.frac (882317220702287284218421069434030294261410901669030279980533230497807535629597723460627078167551944248702337836855232002661193348275960656823) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((9857226118802120562818853340591770479374666381515479297623948952809669505775287418850030822164282002793972853685096763463692818253213 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (882317220702287284218421069434030294261410901669030279980533230497807535629597723460627078167551944248702337836855232002661193348275960656823 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanH0) - ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanP6) / (13 : Rat))) = N3.frac (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((9857226118802120562818853340591770479374666381515479297623948952809669505775287418850030822164282002793972853685096763463692818253213 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (882317220702287284218421069434030294261410901669030279980533230497807535629597723460627078167551944248702337836855232002661193348275960656823 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (154916517142394636037689567184590580943868306780853760381659156042025664895892971827942829790077189931697697952811349778839400447865115169459180347742794390609 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanH0) + ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanP6) / (13 : Rat))) = N3.frac (154916517142394636037689567184590580943868306780853760381659156042025664895892971827942829790077189931697697952811349778839400447865115169459180347742794390609) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8687226563 : Int) * 1099511627776 - (69497812503 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082P04AtanUp - q11EdgeS001G019082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((154916517142394636037689567184590580943868306780853760381659156042025664895892971827942829790077189931697697952811349778839400447865115169459180347742794390609 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanH0) + ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P04AtanUp - q11EdgeS001G019082P04AtanDown)) = N3.frac (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P04AtanSeries.lo = N3.frac (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1845d70328fd05f
  have hBridge52 : q11EdgeS001G019082P04AtanSeries.hi = N3.frac (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e176af3f3167ad84
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanH0) - ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanP6) / (13 : Rat))) = q11EdgeS001G019082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanH0) + ((q11EdgeS001G019082P04AtanDown * q11EdgeS001G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P04AtanUp - q11EdgeS001G019082P04AtanDown)) = q11EdgeS001G019082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_440d886b78b48886 : q11EdgeS001G019082P04AtanShifted.lo = N3.frac (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10a19aeb4eeb6612 : q11EdgeS001G019082P04AtanShifted.hi = N3.frac (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanShifted_exact : atanS q11EdgeS001G019082P04AtanReduced = q11EdgeS001G019082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P04AtanReduced q11EdgeS001G019082P04AtanRatio q11EdgeS001G019082P04AtanIndex q11EdgeS001G019082P04AtanSeries q11EdgeS001G019082P04AtanShifted
    q11EdgeS001G019082P04AtanIndex_exact q11EdgeS001G019082P04AtanRatio_exact q11EdgeS001G019082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P04AtanSeries.lo = N3.frac (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1845d70328fd05f
  have hBridge5 : q11EdgeS001G019082P04AtanSeries.hi = N3.frac (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e176af3f3167ad84
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P04AtanSeries.lo) = N3.frac (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P04AtanSeries.hi) = N3.frac (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P04AtanShifted.lo = N3.frac (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_440d886b78b48886
  have hBridge17 : q11EdgeS001G019082P04AtanShifted.hi = N3.frac (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10a19aeb4eeb6612
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P04AtanSeries.lo) = q11EdgeS001G019082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P04AtanSeries.hi) = q11EdgeS001G019082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21d71ba4775c0fbf : q11EdgeS001G019082P04AtanPositive.lo = N3.frac (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_031b84cbedcc4702 : q11EdgeS001G019082P04AtanPositive.hi = N3.frac (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P04AtanPositive_exact : atanP q11EdgeS001G019082P04AtanMagnitude = q11EdgeS001G019082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P04AtanMagnitude q11EdgeS001G019082P04AtanReduced q11EdgeS001G019082P04AtanShifted q11EdgeS001G019082P04AtanPositive
    q11EdgeS001G019082P04AtanReduced_exact q11EdgeS001G019082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P04AtanMagnitude = N3.frac (517038313504174621219) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (517038313504174621219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484357411491674621218 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P04AtanShifted.lo = N3.frac (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_440d886b78b48886
  have hBridge24 : q11EdgeS001G019082P04AtanShifted.hi = N3.frac (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10a19aeb4eeb6612
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (154916517144626686251165501630028422963170420689464008053664610414889962122025112621198962208463208795388094712190626034591206183235360472069871471736791866449 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P04AtanShifted.hi) = N3.frac (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (154916517142394538982795289932989316917550669037521391626459972448694867037237617069113910534327609262719099522097482421582238393789594876727912037387122140079 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P04AtanShifted.lo) = N3.frac (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P04AtanPositive.lo = N3.frac (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d71ba4775c0fbf
  have hBridge46 : q11EdgeS001G019082P04AtanPositive.hi = N3.frac (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_031b84cbedcc4702
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P04AtanShifted.hi) = q11EdgeS001G019082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P04AtanShifted.lo) = q11EdgeS001G019082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P04AtanValue_exact : atanI q11EdgeS001G019082P04AtanArgument = q11EdgeS001G019082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P04AtanArgument q11EdgeS001G019082P04AtanMagnitude q11EdgeS001G019082P04AtanPositive q11EdgeS001G019082P04AtanValue
    q11EdgeS001G019082P04AtanMagnitude_exact q11EdgeS001G019082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P04AtanArgument = N3.frac (517038313504174621219) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (517038313504174621219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517038313504174621219 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P04AtanPositive.lo = N3.frac (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d71ba4775c0fbf
  have hBridge10 : q11EdgeS001G019082P04AtanPositive.hi = N3.frac (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_031b84cbedcc4702
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1657703345867 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37065028014138078200461130586036504168531964290176677913955912347545960681870812326494232390404892538567371442199631915567006493663413215860447833942603189843059503964094464 rfl
  have hInt13 : (70573370113830099879252699872163466764496283431152648234369345151384321678093863322461349633540922086387357690026188993624659677158904516733439171607324372886688423741218739 : Int) * 1099511627776 < ((1657703345867 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9744457678776750540727482078598163708166016968239148575655154216228752606716033808336529929855536908690308140824477099864800274942747904802150110585473610156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P04AtanPositive.lo) = N3.frac (1657703345867) 1099511627776 := root129_rdn_cert (1657703345867 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1657703345869 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37067063660132380515832904236000173095219764614558135792034237669657124867143778691240784563752076345394412031240827164090257024130574030224909491588795858188546876477800447 rfl
  have hInt17 : (70573370113872674709892368098682528251906826860151606951774163754236213262568047339363876681927665817425223720676814101008976788099037375564526569905571962516528818249015373 : Int) * 1099511627776 ≤ (1657703345869 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9742422032782448225355708428634494781478216643857690697576828894117588421443067443589977756508353101863267551783281851341549744475587090437688452939280941811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G019082P04AtanPositive.hi) = N3.frac (1657703345869) 1099511627776 := root129_rup_cert (1657703345869 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P04AtanValue.lo = N3.frac (1657703345867) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082P04AtanValue.hi = N3.frac (1657703345869) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657703345867 : Int) * 1099511627776 = (1657703345867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P04AtanPositive.lo) = q11EdgeS001G019082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657703345869 : Int) * 1099511627776 = (1657703345869 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P04AtanPositive.hi) = q11EdgeS001G019082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P04 : EV := ⟨⟨((-728476766941 : Rat) / 1099511627776), ((-728476765607 : Rat) / 1099511627776)⟩, ⟨((1107038416583 : Rat) / 2199023255552), ((1107038418197 : Rat) / 2199023255552)⟩, ⟨((1657703345867 : Rat) / 1099511627776), ((1657703345869 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082P04AtU_exact : edge q11EdgeS001G019082P04U q11EdgeS001G019082Y = q11EdgeS001G019082P04 := by
  refine q11Edge082_exact q11EdgeS001G019082P04U q11EdgeS001G019082Y q11EdgeS001G019082P04LogArgument q11EdgeS001G019082P04AtanArgument q11EdgeS001G019082P04LogValue q11EdgeS001G019082P04AtanValue q11EdgeS001G019082P04
    q11EdgeS001G019082P04LogArgument_exact q11EdgeS001G019082P04AtanArgument_exact q11EdgeS001G019082P04LogValue_exact q11EdgeS001G019082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P04U = N3.frac (517038313504174621219) (313151729055571405000) := rfl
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
  have hInt17 : 0 < (313151729055571405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313151729055571404999 rfl
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (517038313504174621219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517038313504174621219 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P04LogValue.lo = N3.frac (1107038416583) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G019082P04LogValue.hi = N3.frac (1107038418197) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1107038416583 : Int) * (2199023255552 : Int) = (1107038416583 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.lo) = N3.frac (1107038416583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1107038418197 : Int) * (2199023255552 : Int) = (1107038418197 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.hi) = N3.frac (1107038418197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P04AtanValue.lo = N3.frac (1657703345867) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082P04AtanValue.hi = N3.frac (1657703345869) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1107038416583 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091984838969 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1091984838969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (517038313504174621219 : Int) * (-1091984838969 : Int) * (688627934709520461346698690560000 : Int) = (-564597999512659461861086285483211 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.lo) - (1 : Rat))) = N3.frac (-564597999512659461861086285483211) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1657703345867 : Int) * (2151962295967251441708433408 : Int) = (338595253825455149108359375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P04AtanValue.lo) = N3.frac (338595253825455149108359375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-564597999512659461861086285483211 : Int) * 2151962295967251441708433408 + (338595253825455149108359375 : Int) * 688627934709520461346698690560000) * (688627934709520461346698690560000 : Int) = (-456247518288513814146411285483211 : Int) * 688627934709520461346698690560000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P04AtanValue.lo)) = N3.frac (-456247518288513814146411285483211) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1107038418197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091984837355 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1091984837355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137725586941904092269339738112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (517038313504174621219 : Int) * (-1091984837355 : Int) * (137725586941904092269339738112000 : Int) = (-112919599735631924773069689367149 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.hi) - (1 : Rat))) = N3.frac (-112919599735631924773069689367149) (137725586941904092269339738112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1657703345869 : Int) * (2151962295967251441708433408 : Int) = (338595253825863660383515625 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P04AtanValue.hi) = N3.frac (338595253825863660383515625) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137725586941904092269339738112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137725586941904092269339738112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-112919599735631924773069689367149 : Int) * 2151962295967251441708433408 + (338595253825863660383515625 : Int) * 137725586941904092269339738112000) * (137725586941904092269339738112000 : Int) = (-91249503490776650508524689367149 : Int) * 137725586941904092269339738112000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P04AtanValue.hi)) = N3.frac (-91249503490776650508524689367149) (137725586941904092269339738112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688627934709520461346698690560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-728476766941 : Int) * 688627934709520461346698690560000 ≤ (-456247518288513814146411285483211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285348258346812512405031447691264 rfl
  have hInt80 : (-456247518288513814146411285483211 : Int) * 1099511627776 < ((-728476766941 : Int)+1) * 688627934709520461346698690560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403279676362707948941667242868735 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P04AtanValue.lo))) = N3.frac (-728476766941) 1099511627776 := root129_rdn_cert (-728476766941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137725586941904092269339738112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-728476765607 : Int)-1) * 137725586941904092269339738112000 < (-91249503490776650508524689367149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6063734226769835176772161765375 rfl
  have hInt84 : (-91249503490776650508524689367149 : Int) * 1099511627776 ≤ (-728476765607 : Int) * 137725586941904092269339738112000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131661852715134257092567576346624 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P04AtanValue.hi))) = N3.frac (-728476765607) 1099511627776 := root129_rup_cert (-728476765607 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P04.g.lo = N3.frac (-728476766941) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-728476766941 : Int) * 1099511627776 = (-728476766941 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P04AtanValue.lo))) = q11EdgeS001G019082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P04.g.hi = N3.frac (-728476765607) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-728476765607 : Int) * 1099511627776 = (-728476765607 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P04AtanValue.hi))) = q11EdgeS001G019082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P04.l.lo = N3.frac (1107038416583) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1107038416583 : Int) * 2199023255552 = (1107038416583 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.lo) = q11EdgeS001G019082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P04.l.hi = N3.frac (1107038418197) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1107038418197 : Int) * 2199023255552 = (1107038418197 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P04LogValue.hi) = q11EdgeS001G019082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P04.a.lo = N3.frac (1657703345867) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657703345867 : Int) * 1099511627776 = (1657703345867 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082P04AtanValue.lo = q11EdgeS001G019082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P04.a.hi = N3.frac (1657703345869) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657703345869 : Int) * 1099511627776 = (1657703345869 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082P04AtanValue.hi = q11EdgeS001G019082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P04_exact : edge (q11EdgeS001G019082X - pinnedEdge 4) q11EdgeS001G019082Y = q11EdgeS001G019082P04 := by
  rw [q11EdgeS001G019082P04U_exact]
  exact q11EdgeS001G019082P04AtU_exact

end Li2Lean.P0.Q11Data
end
