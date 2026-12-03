/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082F04U : Rat := ((34578897925315197515741 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082F04LogArgument : Rat := ((1195982881405382001951065088948779297942779081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082F04AtanArgument : Rat := ((34578897925315197515741 : Rat) / 531695096850000000000)
theorem q11EdgeS001G020082F04U_exact : q11EdgeS001G020082X + frequencyEdge 4 = q11EdgeS001G020082F04U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 2 + (9 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (34578897925315197515741 : Int) * 5010781627963400045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G020082X + frequencyEdge 4) = N3.frac (34578897925315197515741) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082F04U = N3.frac (34578897925315197515741) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34578897925315197515741 : Int) * 5010781627963400045000 = (34578897925315197515741 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X + frequencyEdge 4) = q11EdgeS001G020082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082F04LogArgument_exact : q11EdgeS001G020082F04U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082F04LogArgument := by
  have hBridge1 : q11EdgeS001G020082F04U = N3.frac (34578897925315197515741) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34578897925315197515741 : Int) * (34578897925315197515741 : Int) * (25107932523135541619802086076706002025000000 : Int) = (1195700181729367671071142588948779297942779081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082F04U * q11EdgeS001G020082F04U) = N3.frac (1195700181729367671071142588948779297942779081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04U ^ 2) = (q11EdgeS001G020082F04U * q11EdgeS001G020082F04U) := pow_two q11EdgeS001G020082F04U
  have hBridge8 : (q11EdgeS001G020082F04U ^ 2) = N3.frac (1195700181729367671071142588948779297942779081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1195700181729367671071142588948779297942779081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (1195982881405382001951065088948779297942779081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082F04U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (1195982881405382001951065088948779297942779081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082F04LogArgument = N3.frac (1195982881405382001951065088948779297942779081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1195982881405382001951065088948779297942779081 : Int) * 25107932523135541619802086076706002025000000 = (1195982881405382001951065088948779297942779081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082F04U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082F04AtanArgument_exact : q11EdgeS001G020082F04U / q11EdgeS001G020082Y = q11EdgeS001G020082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G020082F04U = N3.frac (34578897925315197515741) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34578897925315197515741 : Int) * 1002156325592680009 * (531695096850000000000 : Int) = (34578897925315197515741 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082F04U / q11EdgeS001G020082Y) = N3.frac (34578897925315197515741) (531695096850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082F04AtanArgument = N3.frac (34578897925315197515741) (531695096850000000000) := rfl
  have hInt10 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34578897925315197515741 : Int) * 531695096850000000000 = (34578897925315197515741 : Int) * 531695096850000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082F04U / q11EdgeS001G020082Y) = q11EdgeS001G020082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082F04LogK : Int := 6
def q11EdgeS001G020082F04LogDown : Rat := ((818340157235 : Rat) / 1099511627776)
def q11EdgeS001G020082F04LogUp : Rat := ((204585039309 : Rat) / 274877906944)
def q11EdgeS001G020082F04LogY : Rat := ((-281171470541 : Rat) / 1917851785011)
theorem q11EdgeS001G020082F04LogK_exact : logRed q11EdgeS001G020082F04LogArgument = q11EdgeS001G020082F04LogK := by
  have hBridge1 : q11EdgeS001G020082F04LogArgument = N3.frac (1195982881405382001951065088948779297942779081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4622614064236907743619999877913097374284679 : Int) * 1195982881405382001951065088948779297942779081 + (220192056159018192905234240691181799682940388 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082F04LogArgument.num = (1195982881405382001951065088948779297942779081 : Int) ∧ q11EdgeS001G020082F04LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (-4622614064236907743619999877913097374284679) (220192056159018192905234240691181799682940388) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1195982881405382001951065088948779297942779081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1195982881405382001951065088948779297942779081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1195982881405382001951065088948779297942779081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (803453840740337331833666754454592064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1195982881405382001951065088948779297942779081 : Int) * 1 * (803453840740337331833666754454592064800000000 : Int) = (1195982881405382001951065088948779297942779081 : Int) * 25107932523135541619802086076706002025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082F04LogArgument / pow2z (5 : Int)) = N3.frac (1195982881405382001951065088948779297942779081) (803453840740337331833666754454592064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (803453840740337331833666754454592064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803453840740337331833666754454592064799999999 rfl
  have hInt41 : (4 : Int) * 803453840740337331833666754454592064800000000 < (1195982881405382001951065088948779297942779081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374133281254796678518528249027969634628337242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G020082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G020082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1195982881405382001951065088948779297942779081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G020082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G020082F04LogDown_exact : rdn (q11EdgeS001G020082F04LogArgument / pow2z q11EdgeS001G020082F04LogK) = q11EdgeS001G020082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogArgument = N3.frac (1195982881405382001951065088948779297942779081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1606907681480674663667333508909184129600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195982881405382001951065088948779297942779081 : Int) * 1 * (1606907681480674663667333508909184129600000000 : Int) = (1195982881405382001951065088948779297942779081 : Int) * 25107932523135541619802086076706002025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F04LogArgument / pow2z q11EdgeS001G020082F04LogK) = N3.frac (1195982881405382001951065088948779297942779081) (1606907681480674663667333508909184129600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1606907681480674663667333508909184129600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818340157235 : Int) * 1606907681480674663667333508909184129600000000 ≤ (1195982881405382001951065088948779297942779081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1237725612902738433072540616804897799471353856 rfl
  have hInt18 : (1195982881405382001951065088948779297942779081 : Int) * 1099511627776 < ((818340157235 : Int)+1) * 1606907681480674663667333508909184129600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369182068577936230594792892104286330128646143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082F04LogArgument / pow2z q11EdgeS001G020082F04LogK)) = N3.frac (818340157235) 1099511627776 := root129_rdn_cert (818340157235 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F04LogDown = N3.frac (818340157235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818340157235 : Int) * 1099511627776 = (818340157235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082F04LogArgument / pow2z q11EdgeS001G020082F04LogK)) = q11EdgeS001G020082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F04LogUp_exact : rup (q11EdgeS001G020082F04LogArgument / pow2z q11EdgeS001G020082F04LogK) = q11EdgeS001G020082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G020082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G020082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogArgument = N3.frac (1195982881405382001951065088948779297942779081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1606907681480674663667333508909184129600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195982881405382001951065088948779297942779081 : Int) * 1 * (1606907681480674663667333508909184129600000000 : Int) = (1195982881405382001951065088948779297942779081 : Int) * 25107932523135541619802086076706002025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F04LogArgument / pow2z q11EdgeS001G020082F04LogK) = N3.frac (1195982881405382001951065088948779297942779081) (1606907681480674663667333508909184129600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1606907681480674663667333508909184129600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818340157236 : Int)-1) * 1606907681480674663667333508909184129600000000 < (1195982881405382001951065088948779297942779081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1237725612902738433072540616804897799471353855 rfl
  have hInt18 : (1195982881405382001951065088948779297942779081 : Int) * 1099511627776 ≤ (818340157236 : Int) * 1606907681480674663667333508909184129600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369182068577936230594792892104286330128646144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082F04LogArgument / pow2z q11EdgeS001G020082F04LogK)) = N3.frac (818340157236) 1099511627776 := root129_rup_cert (818340157236 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082F04LogUp = N3.frac (204585039309) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818340157236 : Int) * 274877906944 = (204585039309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082F04LogArgument / pow2z q11EdgeS001G020082F04LogK)) = q11EdgeS001G020082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082F04LogY_exact : logCoordinate q11EdgeS001G020082F04LogDown = q11EdgeS001G020082F04LogY := by
  have hBridge1 : q11EdgeS001G020082F04LogDown = N3.frac (818340157235) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818340157235 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281171470541 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082F04LogDown - (1 : Rat)) = N3.frac (-281171470541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818340157235 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917851785011 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082F04LogDown + (1 : Rat)) = N3.frac (1917851785011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281171470541 : Int) * 1099511627776 * (1917851785011 : Int) = (-281171470541 : Int) * 1099511627776 * (1917851785011 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082F04LogDown - (1 : Rat)) / (q11EdgeS001G020082F04LogDown + (1 : Rat))) = N3.frac (-281171470541) (1917851785011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082F04LogDown = ((q11EdgeS001G020082F04LogDown - (1 : Rat)) / (q11EdgeS001G020082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082F04LogDown = N3.frac (-281171470541) (1917851785011) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt23 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281171470541 : Int) * 1917851785011 = (-281171470541 : Int) * 1917851785011 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082F04LogDown = q11EdgeS001G020082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082F04LogH0 : Rat := ((261067042609468531369680076889195033162257065185735086983836148960378672966333125478825022387964323080952554796666535882092652 : Rat) / 259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385)
def q11EdgeS001G020082F04LogH1 : Rat := ((23796391059425553745028840730189053568914470992222771947396459177375954136937783930027246783921142507 : Rat) / 70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185)
def q11EdgeS001G020082F04LogH2 : Rat := ((3891433285209273952189833079481566676299832169613647019941072558142257510752 : Rat) / 19158035602924331219374797832976463658258828671961442765106124178778197900985)
def q11EdgeS001G020082F04LogH3 : Rat := ((151348685304038099623209894144064172757366885333031 : Rat) / 1041719729521234112415931245476403866045353508307357)
def q11EdgeS001G020082F04LogH4 : Rat := ((4574580747176040498273940 : Rat) / 40459710161968668606971331)
def q11EdgeS001G020082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F04LogP1 : Rat := ((79057395846188430832681 : Rat) / 3678155469269878964270121)
def q11EdgeS001G020082F04LogP2 : Rat := ((6250071837980931757573741927064956855017647761 : Rat) / 13528827656119923537869236954239011247342253354641)
def q11EdgeS001G020082F04LogP3 : Rat := ((494114403362373005599166639156301012061619261747738915166555185277241 : Rat) / 49761131436167094076298176189549256255217736810289461727548374490332981561)
def q11EdgeS001G020082F04LogP4 : Rat := ((39063397979922342474023338851126300220821752578739935153753281237820534605105014753468313121 : Rat) / 183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881)
def q11EdgeS001G020082F04LogP5 : Rat := ((3088250517195918137917148132108179050850888051670222574351133752438512545129206941489895045268217519540138467907401 : Rat) / 673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601)
def q11EdgeS001G020082F04LogP6 : Rat := ((244149043610153851781209957595437852938885187792046960588547281457920441621965045422549354657481667855244153159198948809766077166032572081 : Rat) / 2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721)
theorem q11EdgeS001G020082F04LogH6_exact : hsum (q11EdgeS001G020082F04LogY ^ 2) 6 0 = q11EdgeS001G020082F04LogH6 := by
  have hBridge1 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt2 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge6 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge8 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082F04LogH5_exact : hsum (q11EdgeS001G020082F04LogY ^ 2) 5 1 = q11EdgeS001G020082F04LogH5 := by
  have hBridge1 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt2 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge6 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge8 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79057395846188430832681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3678155469269878964270121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH6)) = q11EdgeS001G020082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 5 0 q11EdgeS001G020082F04LogH6 q11EdgeS001G020082F04LogH5 q11EdgeS001G020082F04LogH6_exact hBridge32
theorem q11EdgeS001G020082F04LogH4_exact : hsum (q11EdgeS001G020082F04LogY ^ 2) 4 2 = q11EdgeS001G020082F04LogH4 := by
  have hBridge1 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt2 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge6 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge8 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogH4 = N3.frac (4574580747176040498273940) (40459710161968668606971331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40459710161968668606971331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79057395846188430832681 : Int) * (1 : Int) * (40459710161968668606971331 : Int) = (79057395846188430832681 : Int) * 3678155469269878964270121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH5) = N3.frac (79057395846188430832681) (40459710161968668606971331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40459710161968668606971331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40459710161968668606971331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40459710161968668606971331 + (79057395846188430832681 : Int) * 9) * (40459710161968668606971331 : Int) = (4574580747176040498273940 : Int) * 9 * 40459710161968668606971331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH5)) = N3.frac (4574580747176040498273940) (40459710161968668606971331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40459710161968668606971331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40459710161968668606971331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4574580747176040498273940 : Int) * 40459710161968668606971331 = (4574580747176040498273940 : Int) * 40459710161968668606971331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH5)) = q11EdgeS001G020082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 4 1 q11EdgeS001G020082F04LogH5 q11EdgeS001G020082F04LogH4 q11EdgeS001G020082F04LogH5_exact hBridge32
theorem q11EdgeS001G020082F04LogH3_exact : hsum (q11EdgeS001G020082F04LogY ^ 2) 3 3 = q11EdgeS001G020082F04LogH3 := by
  have hBridge1 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt2 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge6 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge8 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogH3 = N3.frac (151348685304038099623209894144064172757366885333031) (1041719729521234112415931245476403866045353508307357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F04LogH4 = N3.frac (4574580747176040498273940) (40459710161968668606971331) := rfl
  have hInt19 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40459710161968668606971331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148817104217319158916561606496629123720764786901051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79057395846188430832681 : Int) * (4574580747176040498273940 : Int) * (148817104217319158916561606496629123720764786901051 : Int) = (361654440959848672378326806776435576657442633140 : Int) * 3678155469269878964270121 * 40459710161968668606971331 := rfl
  have hBridge23 : ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH4) = N3.frac (361654440959848672378326806776435576657442633140) (148817104217319158916561606496629123720764786901051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148817104217319158916561606496629123720764786901051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1041719729521234112415931245476403866045353508307357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148817104217319158916561606496629123720764786901051 + (361654440959848672378326806776435576657442633140 : Int) * 7) * (1041719729521234112415931245476403866045353508307357 : Int) = (151348685304038099623209894144064172757366885333031 : Int) * 7 * 148817104217319158916561606496629123720764786901051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH4)) = N3.frac (151348685304038099623209894144064172757366885333031) (1041719729521234112415931245476403866045353508307357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1041719729521234112415931245476403866045353508307357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1041719729521234112415931245476403866045353508307357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151348685304038099623209894144064172757366885333031 : Int) * 1041719729521234112415931245476403866045353508307357 = (151348685304038099623209894144064172757366885333031 : Int) * 1041719729521234112415931245476403866045353508307357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH4)) = q11EdgeS001G020082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 3 2 q11EdgeS001G020082F04LogH4 q11EdgeS001G020082F04LogH3 q11EdgeS001G020082F04LogH4_exact hBridge32
theorem q11EdgeS001G020082F04LogH2_exact : hsum (q11EdgeS001G020082F04LogY ^ 2) 2 4 = q11EdgeS001G020082F04LogH2 := by
  have hBridge1 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt2 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge6 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge8 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogH2 = N3.frac (3891433285209273952189833079481566676299832169613647019941072558142257510752) (19158035602924331219374797832976463658258828671961442765106124178778197900985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F04LogH3 = N3.frac (151348685304038099623209894144064172757366885333031) (1041719729521234112415931245476403866045353508307357) := rfl
  have hInt19 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1041719729521234112415931245476403866045353508307357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3831607120584866243874959566595292731651765734392288553021224835755639580197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79057395846188430832681 : Int) * (151348685304038099623209894144064172757366885333031 : Int) * (3831607120584866243874959566595292731651765734392288553021224835755639580197 : Int) = (11965232924881541662974702577254788929613287044271693383969544477323586111 : Int) * 3678155469269878964270121 * 1041719729521234112415931245476403866045353508307357 := rfl
  have hBridge23 : ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH3) = N3.frac (11965232924881541662974702577254788929613287044271693383969544477323586111) (3831607120584866243874959566595292731651765734392288553021224835755639580197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3831607120584866243874959566595292731651765734392288553021224835755639580197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19158035602924331219374797832976463658258828671961442765106124178778197900985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3831607120584866243874959566595292731651765734392288553021224835755639580197 + (11965232924881541662974702577254788929613287044271693383969544477323586111 : Int) * 5) * (19158035602924331219374797832976463658258828671961442765106124178778197900985 : Int) = (3891433285209273952189833079481566676299832169613647019941072558142257510752 : Int) * 5 * 3831607120584866243874959566595292731651765734392288553021224835755639580197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH3)) = N3.frac (3891433285209273952189833079481566676299832169613647019941072558142257510752) (19158035602924331219374797832976463658258828671961442765106124178778197900985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19158035602924331219374797832976463658258828671961442765106124178778197900985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19158035602924331219374797832976463658258828671961442765106124178778197900985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3891433285209273952189833079481566676299832169613647019941072558142257510752 : Int) * 19158035602924331219374797832976463658258828671961442765106124178778197900985 = (3891433285209273952189833079481566676299832169613647019941072558142257510752 : Int) * 19158035602924331219374797832976463658258828671961442765106124178778197900985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH3)) = q11EdgeS001G020082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 2 3 q11EdgeS001G020082F04LogH3 q11EdgeS001G020082F04LogH2 q11EdgeS001G020082F04LogH3_exact hBridge32
theorem q11EdgeS001G020082F04LogH1_exact : hsum (q11EdgeS001G020082F04LogY ^ 2) 1 5 = q11EdgeS001G020082F04LogH1 := by
  have hBridge1 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt2 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge6 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge8 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogH1 = N3.frac (23796391059425553745028840730189053568914470992222771947396459177375954136937783930027246783921142507) (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F04LogH2 = N3.frac (3891433285209273952189833079481566676299832169613647019941072558142257510752) (19158035602924331219374797832976463658258828671961442765106124178778197900985) := rfl
  have hInt19 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19158035602924331219374797832976463658258828671961442765106124178778197900985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79057395846188430832681 : Int) * (3891433285209273952189833079481566676299832169613647019941072558142257510752 : Int) * (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 : Int) = (307646581637823053802783055153393971219027488481116704302940479156889012921270449505396125670486112 : Int) * 3678155469269878964270121 * 19158035602924331219374797832976463658258828671961442765106124178778197900985 := rfl
  have hBridge23 : ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH2) = N3.frac (307646581637823053802783055153393971219027488481116704302940479156889012921270449505396125670486112) (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 + (307646581637823053802783055153393971219027488481116704302940479156889012921270449505396125670486112 : Int) * 3) * (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 : Int) = (23796391059425553745028840730189053568914470992222771947396459177375954136937783930027246783921142507 : Int) * 3 * 70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH2)) = N3.frac (23796391059425553745028840730189053568914470992222771947396459177375954136937783930027246783921142507) (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23796391059425553745028840730189053568914470992222771947396459177375954136937783930027246783921142507 : Int) * 70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 = (23796391059425553745028840730189053568914470992222771947396459177375954136937783930027246783921142507 : Int) * 70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH2)) = q11EdgeS001G020082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 1 4 q11EdgeS001G020082F04LogH2 q11EdgeS001G020082F04LogH1 q11EdgeS001G020082F04LogH2_exact hBridge32
theorem q11EdgeS001G020082F04LogH0_exact : hsum (q11EdgeS001G020082F04LogY ^ 2) 0 6 = q11EdgeS001G020082F04LogH0 := by
  have hBridge1 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt2 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge6 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge8 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082F04LogH0 = N3.frac (261067042609468531369680076889195033162257065185735086983836148960378672966333125478825022387964323080952554796666535882092652) (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082F04LogH1 = N3.frac (23796391059425553745028840730189053568914470992222771947396459177375954136937783930027246783921142507) (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185) := rfl
  have hInt19 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79057395846188430832681 : Int) * (23796391059425553745028840730189053568914470992222771947396459177375954136937783930027246783921142507 : Int) * (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 : Int) = (1881280707695705285570623077138748992836920025168381937847041319477688216498655649744791667887410085974987966086834873871267 : Int) * 3678155469269878964270121 * 70466233433363192073678173025106978793086330511224965729280556094657195372049540441565551974751969185 := rfl
  have hBridge23 : ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH1) = N3.frac (1881280707695705285570623077138748992836920025168381937847041319477688216498655649744791667887410085974987966086834873871267) (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 + (1881280707695705285570623077138748992836920025168381937847041319477688216498655649744791667887410085974987966086834873871267 : Int) * 1) * (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 : Int) = (261067042609468531369680076889195033162257065185735086983836148960378672966333125478825022387964323080952554796666535882092652 : Int) * 1 * 259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH1)) = N3.frac (261067042609468531369680076889195033162257065185735086983836148960378672966333125478825022387964323080952554796666535882092652) (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261067042609468531369680076889195033162257065185735086983836148960378672966333125478825022387964323080952554796666535882092652 : Int) * 259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 = (261067042609468531369680076889195033162257065185735086983836148960378672966333125478825022387964323080952554796666535882092652 : Int) * 259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082F04LogY ^ 2) * q11EdgeS001G020082F04LogH1)) = q11EdgeS001G020082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 0 5 q11EdgeS001G020082F04LogH1 q11EdgeS001G020082F04LogH0 q11EdgeS001G020082F04LogH1_exact hBridge32
theorem q11EdgeS001G020082F04LogP0_exact : (q11EdgeS001G020082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F04LogP0 := by
  have hBridge1 : q11EdgeS001G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082F04LogP1_exact : (q11EdgeS001G020082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F04LogP1 := by
  have hBridge1 : q11EdgeS001G020082F04LogP1 = N3.frac (79057395846188430832681) (3678155469269878964270121) := rfl
  have hBridge2 : q11EdgeS001G020082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt4 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge8 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge10 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79057395846188430832681 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1 * 3678155469269878964270121 := rfl
  have hBridge15 : (q11EdgeS001G020082F04LogP0 * (q11EdgeS001G020082F04LogY ^ 2)) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79057395846188430832681 : Int) * 3678155469269878964270121 = (79057395846188430832681 : Int) * 3678155469269878964270121 := rfl
  have hBridge19 : (q11EdgeS001G020082F04LogP0 * (q11EdgeS001G020082F04LogY ^ 2)) = q11EdgeS001G020082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 0 q11EdgeS001G020082F04LogP0 q11EdgeS001G020082F04LogP1 q11EdgeS001G020082F04LogP0_exact hBridge19
theorem q11EdgeS001G020082F04LogP2_exact : (q11EdgeS001G020082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F04LogP2 := by
  have hBridge1 : q11EdgeS001G020082F04LogP2 = N3.frac (6250071837980931757573741927064956855017647761) (13528827656119923537869236954239011247342253354641) := rfl
  have hBridge2 : q11EdgeS001G020082F04LogP1 = N3.frac (79057395846188430832681) (3678155469269878964270121) := rfl
  have hBridge3 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt4 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge8 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge10 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge9.trans hBridge8
  have hInt11 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13528827656119923537869236954239011247342253354641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79057395846188430832681 : Int) * (79057395846188430832681 : Int) * (13528827656119923537869236954239011247342253354641 : Int) = (6250071837980931757573741927064956855017647761 : Int) * 3678155469269878964270121 * 3678155469269878964270121 := rfl
  have hBridge15 : (q11EdgeS001G020082F04LogP1 * (q11EdgeS001G020082F04LogY ^ 2)) = N3.frac (6250071837980931757573741927064956855017647761) (13528827656119923537869236954239011247342253354641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13528827656119923537869236954239011247342253354641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13528827656119923537869236954239011247342253354641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6250071837980931757573741927064956855017647761 : Int) * 13528827656119923537869236954239011247342253354641 = (6250071837980931757573741927064956855017647761 : Int) * 13528827656119923537869236954239011247342253354641 := rfl
  have hBridge19 : (q11EdgeS001G020082F04LogP1 * (q11EdgeS001G020082F04LogY ^ 2)) = q11EdgeS001G020082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 1 q11EdgeS001G020082F04LogP1 q11EdgeS001G020082F04LogP2 q11EdgeS001G020082F04LogP1_exact hBridge19
theorem q11EdgeS001G020082F04LogP3_exact : (q11EdgeS001G020082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F04LogP3 := by
  have hBridge1 : q11EdgeS001G020082F04LogP3 = N3.frac (494114403362373005599166639156301012061619261747738915166555185277241) (49761131436167094076298176189549256255217736810289461727548374490332981561) := rfl
  have hBridge2 : q11EdgeS001G020082F04LogP2 = N3.frac (6250071837980931757573741927064956855017647761) (13528827656119923537869236954239011247342253354641) := rfl
  have hBridge3 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt4 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge8 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge10 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge9.trans hBridge8
  have hInt11 : (13528827656119923537869236954239011247342253354641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49761131436167094076298176189549256255217736810289461727548374490332981561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6250071837980931757573741927064956855017647761 : Int) * (79057395846188430832681 : Int) * (49761131436167094076298176189549256255217736810289461727548374490332981561 : Int) = (494114403362373005599166639156301012061619261747738915166555185277241 : Int) * 13528827656119923537869236954239011247342253354641 * 3678155469269878964270121 := rfl
  have hBridge15 : (q11EdgeS001G020082F04LogP2 * (q11EdgeS001G020082F04LogY ^ 2)) = N3.frac (494114403362373005599166639156301012061619261747738915166555185277241) (49761131436167094076298176189549256255217736810289461727548374490332981561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49761131436167094076298176189549256255217736810289461727548374490332981561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49761131436167094076298176189549256255217736810289461727548374490332981561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494114403362373005599166639156301012061619261747738915166555185277241 : Int) * 49761131436167094076298176189549256255217736810289461727548374490332981561 = (494114403362373005599166639156301012061619261747738915166555185277241 : Int) * 49761131436167094076298176189549256255217736810289461727548374490332981561 := rfl
  have hBridge19 : (q11EdgeS001G020082F04LogP2 * (q11EdgeS001G020082F04LogY ^ 2)) = q11EdgeS001G020082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 2 q11EdgeS001G020082F04LogP2 q11EdgeS001G020082F04LogP3 q11EdgeS001G020082F04LogP2_exact hBridge19
theorem q11EdgeS001G020082F04LogP4_exact : (q11EdgeS001G020082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F04LogP4 := by
  have hBridge1 : q11EdgeS001G020082F04LogP4 = N3.frac (39063397979922342474023338851126300220821752578739935153753281237820534605105014753468313121) (183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881) := rfl
  have hBridge2 : q11EdgeS001G020082F04LogP3 = N3.frac (494114403362373005599166639156301012061619261747738915166555185277241) (49761131436167094076298176189549256255217736810289461727548374490332981561) := rfl
  have hBridge3 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt4 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge8 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge10 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge9.trans hBridge8
  have hInt11 : (49761131436167094076298176189549256255217736810289461727548374490332981561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (494114403362373005599166639156301012061619261747738915166555185277241 : Int) * (79057395846188430832681 : Int) * (183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881 : Int) = (39063397979922342474023338851126300220821752578739935153753281237820534605105014753468313121 : Int) * 49761131436167094076298176189549256255217736810289461727548374490332981561 * 3678155469269878964270121 := rfl
  have hBridge15 : (q11EdgeS001G020082F04LogP3 * (q11EdgeS001G020082F04LogY ^ 2)) = N3.frac (39063397979922342474023338851126300220821752578739935153753281237820534605105014753468313121) (183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39063397979922342474023338851126300220821752578739935153753281237820534605105014753468313121 : Int) * 183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881 = (39063397979922342474023338851126300220821752578739935153753281237820534605105014753468313121 : Int) * 183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881 := rfl
  have hBridge19 : (q11EdgeS001G020082F04LogP3 * (q11EdgeS001G020082F04LogY ^ 2)) = q11EdgeS001G020082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 3 q11EdgeS001G020082F04LogP3 q11EdgeS001G020082F04LogP4 q11EdgeS001G020082F04LogP3_exact hBridge19
theorem q11EdgeS001G020082F04LogP5_exact : (q11EdgeS001G020082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F04LogP5 := by
  have hBridge1 : q11EdgeS001G020082F04LogP5 = N3.frac (3088250517195918137917148132108179050850888051670222574351133752438512545129206941489895045268217519540138467907401) (673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601) := rfl
  have hBridge2 : q11EdgeS001G020082F04LogP4 = N3.frac (39063397979922342474023338851126300220821752578739935153753281237820534605105014753468313121) (183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881) := rfl
  have hBridge3 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt4 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge8 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge10 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge9.trans hBridge8
  have hInt11 : (183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39063397979922342474023338851126300220821752578739935153753281237820534605105014753468313121 : Int) * (79057395846188430832681 : Int) * (673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601 : Int) = (3088250517195918137917148132108179050850888051670222574351133752438512545129206941489895045268217519540138467907401 : Int) * 183029177748995304087475774091186957904120338990194716179949496349758949018310494653417018116238881 * 3678155469269878964270121 := rfl
  have hBridge15 : (q11EdgeS001G020082F04LogP4 * (q11EdgeS001G020082F04LogY ^ 2)) = N3.frac (3088250517195918137917148132108179050850888051670222574351133752438512545129206941489895045268217519540138467907401) (673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3088250517195918137917148132108179050850888051670222574351133752438512545129206941489895045268217519540138467907401 : Int) * 673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601 = (3088250517195918137917148132108179050850888051670222574351133752438512545129206941489895045268217519540138467907401 : Int) * 673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601 := rfl
  have hBridge19 : (q11EdgeS001G020082F04LogP4 * (q11EdgeS001G020082F04LogY ^ 2)) = q11EdgeS001G020082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 4 q11EdgeS001G020082F04LogP4 q11EdgeS001G020082F04LogP5 q11EdgeS001G020082F04LogP4_exact hBridge19
theorem q11EdgeS001G020082F04LogP6_exact : (q11EdgeS001G020082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F04LogP6 := by
  have hBridge1 : q11EdgeS001G020082F04LogP6 = N3.frac (244149043610153851781209957595437852938885187792046960588547281457920441621965045422549354657481667855244153159198948809766077166032572081) (2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721) := rfl
  have hBridge2 : q11EdgeS001G020082F04LogP5 = N3.frac (3088250517195918137917148132108179050850888051670222574351133752438512545129206941489895045268217519540138467907401) (673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601) := rfl
  have hBridge3 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hInt4 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge8 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge10 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge9.trans hBridge8
  have hInt11 : (673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3088250517195918137917148132108179050850888051670222574351133752438512545129206941489895045268217519540138467907401 : Int) * (79057395846188430832681 : Int) * (2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721 : Int) = (244149043610153851781209957595437852938885187792046960588547281457920441621965045422549354657481667855244153159198948809766077166032572081 : Int) * 673209771173435911906777802109237101738753623793679753366205474391950609739829791763844755117082890896045628131375846774601 * 3678155469269878964270121 := rfl
  have hBridge15 : (q11EdgeS001G020082F04LogP5 * (q11EdgeS001G020082F04LogY ^ 2)) = N3.frac (244149043610153851781209957595437852938885187792046960588547281457920441621965045422549354657481667855244153159198948809766077166032572081) (2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244149043610153851781209957595437852938885187792046960588547281457920441621965045422549354657481667855244153159198948809766077166032572081 : Int) * 2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721 = (244149043610153851781209957595437852938885187792046960588547281457920441621965045422549354657481667855244153159198948809766077166032572081 : Int) * 2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721 := rfl
  have hBridge19 : (q11EdgeS001G020082F04LogP5 * (q11EdgeS001G020082F04LogY ^ 2)) = q11EdgeS001G020082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04LogY ^ 2) 5 q11EdgeS001G020082F04LogP5 q11EdgeS001G020082F04LogP6 q11EdgeS001G020082F04LogP5_exact hBridge19
def q11EdgeS001G020082F04LogPositive : QI := ⟨((2124003460743 : Rat) / 549755813888), ((4248006921553 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F04LogPositive_exact : logPos q11EdgeS001G020082F04LogArgument q11EdgeS001G020082F04LogK = q11EdgeS001G020082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082F04LogArgument q11EdgeS001G020082F04LogK q11EdgeS001G020082F04LogDown q11EdgeS001G020082F04LogUp q11EdgeS001G020082F04LogY q11EdgeS001G020082F04LogH0 q11EdgeS001G020082F04LogP6 q11EdgeS001G020082F04LogPositive
    q11EdgeS001G020082F04LogDown_exact q11EdgeS001G020082F04LogUp_exact q11EdgeS001G020082F04LogY_exact q11EdgeS001G020082F04LogH0_exact q11EdgeS001G020082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F04LogDown = N3.frac (818340157235) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082F04LogUp = N3.frac (204585039309) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G020082F04LogY = N3.frac (-281171470541) (1917851785011) := rfl
  have hBridge7 : q11EdgeS001G020082F04LogH0 = N3.frac (261067042609468531369680076889195033162257065185735086983836148960378672966333125478825022387964323080952554796666535882092652) (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385) := rfl
  have hBridge8 : q11EdgeS001G020082F04LogP6 = N3.frac (244149043610153851781209957595437852938885187792046960588547281457920441621965045422549354657481667855244153159198948809766077166032572081) (2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818340157235 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818340157234 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917851785011 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917851785010 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281171470541 : Int) * 1 < (0 : Int) * 1917851785011 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281171470540 rfl
  have hBridge16 : q11EdgeS001G020082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082F04LogY) = N3.frac (281171470541) (1917851785011) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281171470541) (1917851785011))
  have hInt18 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281171470541 : Int) * (261067042609468531369680076889195033162257065185735086983836148960378672966333125478825022387964323080952554796666535882092652 : Int) * (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 : Int) = (-73404604280294172935676536119644916187985080476940029703305758300583999822158007475361906301651176140115057619229613138772333551250564732 : Int) * 1917851785011 * 259185761901772826084109453812056284169420145160566705045989107640900984749834469829080230720076912994977566830579701008221385 := rfl
  have hBridge22 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0) = N3.frac (-73404604280294172935676536119644916187985080476940029703305758300583999822158007475361906301651176140115057619229613138772333551250564732) (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73404604280294172935676536119644916187985080476940029703305758300583999822158007475361906301651176140115057619229613138772333551250564732 : Int) * (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 : Int) = (-146809208560588345871353072239289832375970160953880059406611516601167999644316014950723812603302352280230115238459226277544667102501129464 : Int) * 1 * 497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) = N3.frac (-146809208560588345871353072239289832375970160953880059406611516601167999644316014950723812603302352280230115238459226277544667102501129464) (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4748927441527556225195186285264799719202422324336155824474587012560602268424777085394497247372041939554484063115496064189202309902624933155691830030173622948931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281171470541 : Int) * (244149043610153851781209957595437852938885187792046960588547281457920441621965045422549354657481667855244153159198948809766077166032572081 : Int) * (4748927441527556225195186285264799719202422324336155824474587012560602268424777085394497247372041939554484063115496064189202309902624933155691830030173622948931 : Int) = (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821 : Int) * 1917851785011 * 2476170201807497002681729035820826320949714701131458374277937734611512199491500565149298406891958888824494075979091694697060388981496434499965996721 := rfl
  have hBridge32 : ((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) = N3.frac (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821) (4748927441527556225195186285264799719202422324336155824474587012560602268424777085394497247372041939554484063115496064189202309902624933155691830030173622948931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917851785011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281171470541 : Int) * (-281171470541 : Int) * (3678155469269878964270121 : Int) = (79057395846188430832681 : Int) * 1917851785011 * 1917851785011 := rfl
  have hBridge37 : (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) = N3.frac (79057395846188430832681) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082F04LogY ^ 2) = (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogY) := pow_two q11EdgeS001G020082F04LogY
  have hBridge39 : (q11EdgeS001G020082F04LogY ^ 2) = N3.frac (79057395846188430832681) (3678155469269878964270121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3678155469269878964270121 - (79057395846188430832681 : Int) * 1) * (3678155469269878964270121 : Int) = (3599098073423690533437440 : Int) * 1 * 3678155469269878964270121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2)) = N3.frac (3599098073423690533437440) (3678155469269878964270121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4748927441527556225195186285264799719202422324336155824474587012560602268424777085394497247372041939554484063115496064189202309902624933155691830030173622948931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3678155469269878964270121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4646855128454776835936670737815318872664305885866863973305147490256135939397182876121419331615843826600342639144357483536308296111317861550502188006137229475840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3599098073423690533437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821 : Int) * 3678155469269878964270121 * (4646855128454776835936670737815318872664305885866863973305147490256135939397182876121419331615843826600342639144357483536308296111317861550502188006137229475840 : Int) = (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821 : Int) * 4748927441527556225195186285264799719202422324336155824474587012560602268424777085394497247372041939554484063115496064189202309902624933155691830030173622948931 * (3599098073423690533437440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))) = N3.frac (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821) (4646855128454776835936670737815318872664305885866863973305147490256135939397182876121419331615843826600342639144357483536308296111317861550502188006137229475840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4646855128454776835936670737815318872664305885866863973305147490256135939397182876121419331615843826600342639144357483536308296111317861550502188006137229475840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821 : Int) * (2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920 : Int) = (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821 : Int) * 1 * 4646855128454776835936670737815318872664305885866863973305147490256135939397182876121419331615843826600342639144357483536308296111317861550502188006137229475840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2)))) = N3.frac (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821) (2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G020082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G020082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G020082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204585039309 : Int) * 1099511627776 - (818340157235 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G020082F04LogUp - q11EdgeS001G020082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818340157235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818340157235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818340157235 : Int) = (1 : Int) * 1099511627776 * (818340157235 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082F04LogUp - q11EdgeS001G020082F04LogDown) / q11EdgeS001G020082F04LogDown) = N3.frac (1) (818340157235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (178903922445508908183561823405889776597575776605874262972248178374861233666791540730674644267209987324113191607057763116147869400285737669694334238236283334819840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146809208560588345871353072239289832375970160953880059406611516601167999644316014950723812603302352280230115238459226277544667102501129464 : Int) * 2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920 - (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821 : Int) * 497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235) * (178903922445508908183561823405889776597575776605874262972248178374861233666791540730674644267209987324113191607057763116147869400285737669694334238236283334819840 : Int) = (-52838073974412905539015359492654870931548788370279353792119329516076815612586992582267493882629605633892317383158799326210048130543636678884383150719615832041433 : Int) * 497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 * 2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) = N3.frac (-52838073974412905539015359492654870931548788370279353792119329516076815612586992582267493882629605633892317383158799326210048130543636678884383150719615832041433) (178903922445508908183561823405889776597575776605874262972248178374861233666791540730674644267209987324113191607057763116147869400285737669694334238236283334819840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (178903922445508908183561823405889776597575776605874262972248178374861233666791540730674644267209987324113191607057763116147869400285737669694334238236283334819840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17061607594061747377735311832989671382672860775554109856819932782636760107688097069804634501191138012324637566285873710264956417110990302056725906203869184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52838073974412905539015359492654870931548788370279353792119329516076815612586992582267493882629605633892317383158799326210048130543636678884383150719615832041433 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 178903922445508908183561823405889776597575776605874262972248178374861233666791540730674644267209987324113191607057763116147869400285737669694334238236283334819840) * (17061607594061747377735311832989671382672860775554109856819932782636760107688097069804634501191138012324637566285873710264956417110990302056725906203869184000000000000000000000 : Int) = (65918199790087202830587976788834982409100252189303435271522153332396455800773276734314506688856472124055130069094752685304412898133689682363112824493453134944245377534661818743 : Int) * 178903922445508908183561823405889776597575776605874262972248178374861233666791540730674644267209987324113191607057763116147869400285737669694334238236283334819840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) + ((q11EdgeS001G020082F04LogK : Rat) * L2.lo)) = N3.frac (65918199790087202830587976788834982409100252189303435271522153332396455800773276734314506688856472124055130069094752685304412898133689682363112824493453134944245377534661818743) (17061607594061747377735311832989671382672860775554109856819932782636760107688097069804634501191138012324637566285873710264956417110990302056725906203869184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (59634640815169636061187274468629925532525258868624754324082726124953744555597180243558214755736662441371063869019254372049289800095245889898111412745427778273280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146809208560588345871353072239289832375970160953880059406611516601167999644316014950723812603302352280230115238459226277544667102501129464 : Int) * 2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920 + (68647745623045698024578155969381513463602046852652784813211309970431312982632055027558062770194667918608328062364199318423309578990260106719350565821 : Int) * 497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235) * (59634640815169636061187274468629925532525258868624754324082726124953744555597180243558214755736662441371063869019254372049289800095245889898111412745427778273280 : Int) = (-17612691321280384237688773998956611637421345098961546192270266884947424625713523460980719136128554655760779507897705601535320478502149001239961031428278614968333 : Int) * 497079876112751052550823377215752403106722286937015588480784950935164972794777727248478344562831225462628268623928825398520059608512660235 * 2323427564227388417968335368907659436332152942933431986652573745128067969698591438060709665807921913300171319572178741768154148055658930775251094003068614737920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) = N3.frac (-17612691321280384237688773998956611637421345098961546192270266884947424625713523460980719136128554655760779507897705601535320478502149001239961031428278614968333) (59634640815169636061187274468629925532525258868624754324082726124953744555597180243558214755736662441371063869019254372049289800095245889898111412745427778273280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (59634640815169636061187274468629925532525258868624754324082726124953744555597180243558214755736662441371063869019254372049289800095245889898111412745427778273280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818340157235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11926928163033927212237454893725985106505051773724950864816545224990748911119436048711642951147332488274212773803850874409857960019049177979622282549085555654656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17612691321280384237688773998956611637421345098961546192270266884947424625713523460980719136128554655760779507897705601535320478502149001239961031428278614968333 : Int) * 818340157235 + (1 : Int) * 59634640815169636061187274468629925532525258868624754324082726124953744555597180243558214755736662441371063869019254372049289800095245889898111412745427778273280) * (11926928163033927212237454893725985106505051773724950864816545224990748911119436048711642951147332488274212773803850874409857960019049177979622282549085555654656 : Int) = (-3522538264241502311438570177681999310725560603912617080023170834299405074041346624658098898828935353172172851984459113206000400489808614044217691502688019615337 : Int) * 59634640815169636061187274468629925532525258868624754324082726124953744555597180243558214755736662441371063869019254372049289800095245889898111412745427778273280 * 818340157235 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) + ((q11EdgeS001G020082F04LogUp - q11EdgeS001G020082F04LogDown) / q11EdgeS001G020082F04LogDown)) = N3.frac (-3522538264241502311438570177681999310725560603912617080023170834299405074041346624658098898828935353172172851984459113206000400489808614044217691502688019615337) (11926928163033927212237454893725985106505051773724950864816545224990748911119436048711642951147332488274212773803850874409857960019049177979622282549085555654656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11926928163033927212237454893725985106505051773724950864816545224990748911119436048711642951147332488274212773803850874409857960019049177979622282549085555654656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5687202531353915792578437277663223794224286925184703285606644260878920035896032356601544833730379337441545855428624570088318805703663434018908635401289728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3522538264241502311438570177681999310725560603912617080023170834299405074041346624658098898828935353172172851984459113206000400489808614044217691502688019615337 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 11926928163033927212237454893725985106505051773724950864816545224990748911119436048711642951147332488274212773803850874409857960019049177979622282549085555654656) * (5687202531353915792578437277663223794224286925184703285606644260878920035896032356601544833730379337441545855428624570088318805703663434018908635401289728000000000000000000000 : Int) = (21972733263705417595589205864441942846483033836636092684557385641350124532614284405144083005903242928830022593889432476982190509273947778404675767426219975411177139770739021699 : Int) * 11926928163033927212237454893725985106505051773724950864816545224990748911119436048711642951147332488274212773803850874409857960019049177979622282549085555654656 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) + ((q11EdgeS001G020082F04LogUp - q11EdgeS001G020082F04LogDown) / q11EdgeS001G020082F04LogDown)) + ((q11EdgeS001G020082F04LogK : Rat) * L2.hi)) = N3.frac (21972733263705417595589205864441942846483033836636092684557385641350124532614284405144083005903242928830022593889432476982190509273947778404675767426219975411177139770739021699) (5687202531353915792578437277663223794224286925184703285606644260878920035896032356601544833730379337441545855428624570088318805703663434018908635401289728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17061607594061747377735311832989671382672860775554109856819932782636760107688097069804634501191138012324637566285873710264956417110990302056725906203869184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248006921486 : Int) * 17061607594061747377735311832989671382672860775554109856819932782636760107688097069804634501191138012324637566285873710264956417110990302056725906203869184000000000000000000000 ≤ (65918199790087202830587976788834982409100252189303435271522153332396455800773276734314506688856472124055130069094752685304412898133689682363112824493453134944245377534661818743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9959240559245924053775225339211894830831192295284445937657013644255987481130070134630237352487513845013232846783872863364368103129109003535738032014534633099678187792596205568 rfl
  have hInt115 : (65918199790087202830587976788834982409100252189303435271522153332396455800773276734314506688856472124055130069094752685304412898133689682363112824493453134944245377534661818743 : Int) * 1099511627776 < ((4248006921486 : Int)+1) * 17061607594061747377735311832989671382672860775554109856819932782636760107688097069804634501191138012324637566285873710264956417110990302056725906203869184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7102367034815823323960086493777776551841668480269663919162919138380772626558026935174397148703624167311404719502000846900588313981881298520987874189334550900321812207403794431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) + ((q11EdgeS001G020082F04LogK : Rat) * L2.lo))) = N3.frac (4248006921486) 1099511627776 := root129_rdn_cert (4248006921486 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5687202531353915792578437277663223794224286925184703285606644260878920035896032356601544833730379337441545855428624570088318805703663434018908635401289728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248006921553 : Int)-1) * 5687202531353915792578437277663223794224286925184703285606644260878920035896032356601544833730379337441545855428624570088318805703663434018908635401289728000000000000000000000 < (21972733263705417595589205864441942846483033836636092684557385641350124532614284405144083005903242928830022593889432476982190509273947778404675767426219975411177139770739021699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5115177244356309446655014677769191600401588459676067150395671697965299951470219813035228208809240358831786289099308441568222227971049862523179535270653997605129202749275111423 rfl
  have hInt119 : (21972733263705417595589205864441942846483033836636092684557385641350124532614284405144083005903242928830022593889432476982190509273947778404675767426219975411177139770739021699 : Int) * 1099511627776 ≤ (4248006921553 : Int) * 5687202531353915792578437277663223794224286925184703285606644260878920035896032356601544833730379337441545855428624570088318805703663434018908635401289728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572025286997606345923422599894032193822698465508636135210972562913620084425812543566316624921138978609759566329316128520096577732613571495729100130635730394870797250724888576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) + ((q11EdgeS001G020082F04LogUp - q11EdgeS001G020082F04LogDown) / q11EdgeS001G020082F04LogDown)) + ((q11EdgeS001G020082F04LogK : Rat) * L2.hi))) = N3.frac (4248006921553) 1099511627776 := root129_rup_cert (4248006921553 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082F04LogPositive.lo = N3.frac (2124003460743) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G020082F04LogPositive.hi = N3.frac (4248006921553) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248006921486 : Int) * 549755813888 = (2124003460743 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) + ((q11EdgeS001G020082F04LogK : Rat) * L2.lo))) = q11EdgeS001G020082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248006921553 : Int) * 1099511627776 = (4248006921553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082F04LogY * q11EdgeS001G020082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082F04LogY) * q11EdgeS001G020082F04LogP6) / ((1 : Rat) - (q11EdgeS001G020082F04LogY ^ 2))))) + ((q11EdgeS001G020082F04LogUp - q11EdgeS001G020082F04LogDown) / q11EdgeS001G020082F04LogDown)) + ((q11EdgeS001G020082F04LogK : Rat) * L2.hi))) = q11EdgeS001G020082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082F04LogValue : QI := ⟨((2124003460743 : Rat) / 549755813888), ((4248006921553 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082F04LogValue_exact : logI q11EdgeS001G020082F04LogArgument = q11EdgeS001G020082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082F04LogArgument q11EdgeS001G020082F04LogK q11EdgeS001G020082F04LogPositive q11EdgeS001G020082F04LogValue q11EdgeS001G020082F04LogK_exact q11EdgeS001G020082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F04LogArgument = N3.frac (1195982881405382001951065088948779297942779081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (1195982881405382001951065088948779297942779081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195982881405382001951065088948779297942779080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F04LogPositive.lo = N3.frac (2124003460743) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G020082F04LogPositive.hi = N3.frac (4248006921553) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082F04LogValue.lo = N3.frac (2124003460743) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G020082F04LogValue.hi = N3.frac (4248006921553) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124003460743 : Int) * 549755813888 = (2124003460743 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G020082F04LogPositive.lo = q11EdgeS001G020082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248006921553 : Int) * 1099511627776 = (4248006921553 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082F04LogPositive.hi = q11EdgeS001G020082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082F04AtanMagnitude : Rat := ((34578897925315197515741 : Rat) / 531695096850000000000)
def q11EdgeS001G020082F04AtanReduced : Rat := ((531695096850000000000 : Rat) / 34578897925315197515741)
def q11EdgeS001G020082F04AtanRatio : Rat := ((531695096850000000000 : Rat) / 34578897925315197515741)
def q11EdgeS001G020082F04AtanDown : Rat := ((16906407563 : Rat) / 1099511627776)
def q11EdgeS001G020082F04AtanUp : Rat := ((4226601891 : Rat) / 274877906944)
def q11EdgeS001G020082F04AtanIndex : Nat := 0
theorem q11EdgeS001G020082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082F04AtanArgument = q11EdgeS001G020082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082F04AtanArgument = N3.frac (34578897925315197515741) (531695096850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (0 : Int) * 531695096850000000000 ≤ (34578897925315197515741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34578897925315197515741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082F04AtanMagnitude = N3.frac (34578897925315197515741) (531695096850000000000) := rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34578897925315197515741 : Int) * 531695096850000000000 = (34578897925315197515741 : Int) * 531695096850000000000 := rfl
  have hBridge11 : q11EdgeS001G020082F04AtanArgument = q11EdgeS001G020082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082F04AtanMagnitude = q11EdgeS001G020082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G020082F04AtanMagnitude = N3.frac (34578897925315197515741) (531695096850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt5 : (1 : Int) * 531695096850000000000 < (34578897925315197515741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34047202828465197515740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (531695096850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 531695096850000000000 * (34578897925315197515741 : Int) = (531695096850000000000 : Int) * 1 * (34578897925315197515741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082F04AtanMagnitude) = N3.frac (531695096850000000000) (34578897925315197515741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082F04AtanReduced = N3.frac (531695096850000000000) (34578897925315197515741) := rfl
  have hInt14 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531695096850000000000 : Int) * 34578897925315197515741 = (531695096850000000000 : Int) * 34578897925315197515741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082F04AtanMagnitude) = q11EdgeS001G020082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082F04AtanIndex_exact : atIdx q11EdgeS001G020082F04AtanReduced = q11EdgeS001G020082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G020082F04AtanReduced = N3.frac (531695096850000000000) (34578897925315197515741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34578897925315197515741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34578897925315197515740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (531695096850000000000 : Int) * 8 < (1 : Int) * 34578897925315197515741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30325337150515197515740 rfl
  have hBridge13 : q11EdgeS001G020082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082F04AtanIndex]
theorem q11EdgeS001G020082F04AtanRatio_exact : (q11EdgeS001G020082F04AtanReduced - (q11EdgeS001G020082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082F04AtanReduced * ((q11EdgeS001G020082F04AtanIndex : Rat) / 4)) = q11EdgeS001G020082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G020082F04AtanReduced = N3.frac (531695096850000000000) (34578897925315197515741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((531695096850000000000 : Int) * 1 - (0 : Int) * 34578897925315197515741) * (34578897925315197515741 : Int) = (531695096850000000000 : Int) * 34578897925315197515741 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082F04AtanReduced - ((q11EdgeS001G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (531695096850000000000) (34578897925315197515741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531695096850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34578897925315197515741 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082F04AtanReduced * ((q11EdgeS001G020082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082F04AtanReduced * ((q11EdgeS001G020082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (531695096850000000000 : Int) * 1 * (34578897925315197515741 : Int) = (531695096850000000000 : Int) * 34578897925315197515741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F04AtanReduced - ((q11EdgeS001G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F04AtanReduced * ((q11EdgeS001G020082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (531695096850000000000) (34578897925315197515741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082F04AtanRatio = N3.frac (531695096850000000000) (34578897925315197515741) := rfl
  have hInt35 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34578897925315197515741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (531695096850000000000 : Int) * 34578897925315197515741 = (531695096850000000000 : Int) * 34578897925315197515741 := rfl
  have hBridge38 : ((q11EdgeS001G020082F04AtanReduced - ((q11EdgeS001G020082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082F04AtanReduced * ((q11EdgeS001G020082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082F04AtanDown_exact : rdn q11EdgeS001G020082F04AtanRatio = q11EdgeS001G020082F04AtanDown := by
  have hBridge1 : q11EdgeS001G020082F04AtanRatio = N3.frac (531695096850000000000) (34578897925315197515741) := rfl
  have hInt2 : 0 < (34578897925315197515741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16906407563 : Int) * 34578897925315197515741 ≤ (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13307605666637546050817 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 < ((16906407563 : Int)+1) * 34578897925315197515741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21271292258677651464923 rfl
  have hBridge5 : (rdn q11EdgeS001G020082F04AtanRatio) = N3.frac (16906407563) 1099511627776 := root129_rdn_cert (16906407563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16906407563 : Int) * 1099511627776 = (16906407563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082F04AtanRatio) = q11EdgeS001G020082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082F04AtanUp_exact : rup q11EdgeS001G020082F04AtanRatio = q11EdgeS001G020082F04AtanUp := by
  have hBridge1 : q11EdgeS001G020082F04AtanRatio = N3.frac (531695096850000000000) (34578897925315197515741) := rfl
  have hInt2 : 0 < (34578897925315197515741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16906407564 : Int)-1) * 34578897925315197515741 < (531695096850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13307605666637546050816 rfl
  have hInt4 : (531695096850000000000 : Int) * 1099511627776 ≤ (16906407564 : Int) * 34578897925315197515741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21271292258677651464924 rfl
  have hBridge5 : (rup q11EdgeS001G020082F04AtanRatio) = N3.frac (16906407564) 1099511627776 := root129_rup_cert (16906407564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082F04AtanUp = N3.frac (4226601891) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16906407564 : Int) * 274877906944 = (4226601891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082F04AtanRatio) = q11EdgeS001G020082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082F04AtanH0 : Rat := ((8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G020082F04AtanH1 : Rat := ((2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G020082F04AtanH2 : Rat := ((1224218274554959573321266149582576793518847594575195127881598244757802768013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G020082F04AtanH3 : Rat := ((144662060418044167639887585908368898912083059115279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G020082F04AtanH4 : Rat := ((13295611576210744549377215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G020082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082F04AtanP1 : Rat := ((285826616686263598969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G020082F04AtanP2 : Rat := ((81696854806316260825538445077884457862961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G020082F04AtanP3 : Rat := ((23351135603198289861367462721874491376385865931761046462887209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G020082F04AtanP4 : Rat := ((6674376085244320327125780109507634090143087503379865565499682847897347539055687521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G020082F04AtanP5 : Rat := ((1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G020082F04AtanP6 : Rat := ((545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G020082F04AtanH6_exact : hsum (-q11EdgeS001G020082F04AtanDown ^ 2) 6 0 = q11EdgeS001G020082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge8 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (-285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082F04AtanH5_exact : hsum (-q11EdgeS001G020082F04AtanDown ^ 2) 5 1 = q11EdgeS001G020082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge8 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (-285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-285826616686263598969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH6)) = q11EdgeS001G020082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F04AtanDown ^ 2) 5 0 q11EdgeS001G020082F04AtanH6 q11EdgeS001G020082F04AtanH5 q11EdgeS001G020082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f54035731b7251a : q11EdgeS001G020082F04AtanH4 = N3.frac (13295611576210744549377215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanH4_exact : hsum (-q11EdgeS001G020082F04AtanDown ^ 2) 4 2 = q11EdgeS001G020082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge8 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (-285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F04AtanH4 = N3.frac (13295611576210744549377215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f54035731b7251a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-285826616686263598969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-285826616686263598969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH5) = N3.frac (-285826616686263598969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-285826616686263598969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295611576210744549377215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH5)) = N3.frac (13295611576210744549377215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295611576210744549377215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295611576210744549377215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH5)) = q11EdgeS001G020082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F04AtanDown ^ 2) 4 1 q11EdgeS001G020082F04AtanH5 q11EdgeS001G020082F04AtanH4 q11EdgeS001G020082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4bac72968bc1230a : q11EdgeS001G020082F04AtanH3 = N3.frac (144662060418044167639887585908368898912083059115279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanH3_exact : hsum (-q11EdgeS001G020082F04AtanDown ^ 2) 3 3 = q11EdgeS001G020082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge8 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (-285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F04AtanH3 = N3.frac (144662060418044167639887585908368898912083059115279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bac72968bc1230a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F04AtanH4 = N3.frac (13295611576210744549377215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f54035731b7251a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-285826616686263598969 : Int) * (13295611576210744549377215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3800239673603037468173218649017147693466091335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH4) = N3.frac (-3800239673603037468173218649017147693466091335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3800239673603037468173218649017147693466091335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144662060418044167639887585908368898912083059115279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH4)) = N3.frac (144662060418044167639887585908368898912083059115279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144662060418044167639887585908368898912083059115279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144662060418044167639887585908368898912083059115279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH4)) = q11EdgeS001G020082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F04AtanDown ^ 2) 3 2 q11EdgeS001G020082F04AtanH4 q11EdgeS001G020082F04AtanH3 q11EdgeS001G020082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fa7b1fa2a79640a7 : q11EdgeS001G020082F04AtanH2 = N3.frac (1224218274554959573321266149582576793518847594575195127881598244757802768013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanH2_exact : hsum (-q11EdgeS001G020082F04AtanDown ^ 2) 2 4 = q11EdgeS001G020082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge8 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (-285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F04AtanH2 = N3.frac (1224218274554959573321266149582576793518847594575195127881598244757802768013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa7b1fa2a79640a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F04AtanH3 = N3.frac (144662060418044167639887585908368898912083059115279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4bac72968bc1230a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-285826616686263598969 : Int) * (144662060418044167639887585908368898912083059115279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-41348267292153415991803686453147589919749191921762019334970547596547351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH3) = N3.frac (-41348267292153415991803686453147589919749191921762019334970547596547351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-41348267292153415991803686453147589919749191921762019334970547596547351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224218274554959573321266149582576793518847594575195127881598244757802768013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH3)) = N3.frac (1224218274554959573321266149582576793518847594575195127881598244757802768013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224218274554959573321266149582576793518847594575195127881598244757802768013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224218274554959573321266149582576793518847594575195127881598244757802768013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH3)) = q11EdgeS001G020082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F04AtanDown ^ 2) 2 3 q11EdgeS001G020082F04AtanH3 q11EdgeS001G020082F04AtanH2 q11EdgeS001G020082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b80b1ed2dc976f58 : q11EdgeS001G020082F04AtanH1 = N3.frac (2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanH1_exact : hsum (-q11EdgeS001G020082F04AtanDown ^ 2) 1 5 = q11EdgeS001G020082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge8 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (-285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F04AtanH1 = N3.frac (2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b80b1ed2dc976f58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F04AtanH2 = N3.frac (1224218274554959573321266149582576793518847594575195127881598244757802768013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa7b1fa2a79640a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-285826616686263598969 : Int) * (1224218274554959573321266149582576793518847594575195127881598244757802768013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-349914167501539439878927297946290481728075187554232324928666484126122313131831899329271572978597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH2) = N3.frac (-349914167501539439878927297946290481728075187554232324928666484126122313131831899329271572978597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-349914167501539439878927297946290481728075187554232324928666484126122313131831899329271572978597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH2)) = N3.frac (2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH2)) = q11EdgeS001G020082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F04AtanDown ^ 2) 1 4 q11EdgeS001G020082F04AtanH2 q11EdgeS001G020082F04AtanH1 q11EdgeS001G020082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_38d3b14b139f3f64 : q11EdgeS001G020082F04AtanH0 = N3.frac (8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanH0_exact : hsum (-q11EdgeS001G020082F04AtanDown ^ 2) 0 6 = q11EdgeS001G020082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge8 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (-285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082F04AtanH0 = N3.frac (8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38d3b14b139f3f64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082F04AtanH1 = N3.frac (2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b80b1ed2dc976f58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-285826616686263598969 : Int) * (2466715112321149605726371143327886401884395648134379716963904390550537660963508003377191938838766683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-705052834883630887647236089618715580935455485088557728729051381202687165538987322585011486033830796972021682492870349827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH1) = N3.frac (-705052834883630887647236089618715580935455485088557728729051381202687165538987322585011486033830796972021682492870349827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-705052834883630887647236089618715580935455485088557728729051381202687165538987322585011486033830796972021682492870349827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH1)) = N3.frac (8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082F04AtanDown ^ 2)) * q11EdgeS001G020082F04AtanH1)) = q11EdgeS001G020082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082F04AtanDown ^ 2) 0 5 q11EdgeS001G020082F04AtanH1 q11EdgeS001G020082F04AtanH0 q11EdgeS001G020082F04AtanH1_exact hBridge33
theorem q11EdgeS001G020082F04AtanP0_exact : (q11EdgeS001G020082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_086057add9dbd22f : q11EdgeS001G020082F04AtanP1 = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanP1_exact : (q11EdgeS001G020082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G020082F04AtanP1 = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_086057add9dbd22f
  have hBridge2 : q11EdgeS001G020082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge10 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (285826616686263598969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F04AtanP0 * (q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285826616686263598969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (285826616686263598969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F04AtanP0 * (q11EdgeS001G020082F04AtanDown ^ 2)) = q11EdgeS001G020082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04AtanDown ^ 2) 0 q11EdgeS001G020082F04AtanP0 q11EdgeS001G020082F04AtanP1 q11EdgeS001G020082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19b88558c75fad2b : q11EdgeS001G020082F04AtanP2 = N3.frac (81696854806316260825538445077884457862961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanP2_exact : (q11EdgeS001G020082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G020082F04AtanP2 = N3.frac (81696854806316260825538445077884457862961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19b88558c75fad2b
  have hBridge2 : q11EdgeS001G020082F04AtanP1 = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_086057add9dbd22f
  have hBridge3 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge10 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285826616686263598969 : Int) * (285826616686263598969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (81696854806316260825538445077884457862961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F04AtanP1 * (q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (81696854806316260825538445077884457862961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81696854806316260825538445077884457862961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (81696854806316260825538445077884457862961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F04AtanP1 * (q11EdgeS001G020082F04AtanDown ^ 2)) = q11EdgeS001G020082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04AtanDown ^ 2) 1 q11EdgeS001G020082F04AtanP1 q11EdgeS001G020082F04AtanP2 q11EdgeS001G020082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09947fcb9a5f555b : q11EdgeS001G020082F04AtanP3 = N3.frac (23351135603198289861367462721874491376385865931761046462887209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanP3_exact : (q11EdgeS001G020082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G020082F04AtanP3 = N3.frac (23351135603198289861367462721874491376385865931761046462887209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09947fcb9a5f555b
  have hBridge2 : q11EdgeS001G020082F04AtanP2 = N3.frac (81696854806316260825538445077884457862961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19b88558c75fad2b
  have hBridge3 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge10 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81696854806316260825538445077884457862961 : Int) * (285826616686263598969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23351135603198289861367462721874491376385865931761046462887209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F04AtanP2 * (q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (23351135603198289861367462721874491376385865931761046462887209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23351135603198289861367462721874491376385865931761046462887209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23351135603198289861367462721874491376385865931761046462887209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F04AtanP2 * (q11EdgeS001G020082F04AtanDown ^ 2)) = q11EdgeS001G020082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04AtanDown ^ 2) 2 q11EdgeS001G020082F04AtanP2 q11EdgeS001G020082F04AtanP3 q11EdgeS001G020082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_437719b4f5505f37 : q11EdgeS001G020082F04AtanP4 = N3.frac (6674376085244320327125780109507634090143087503379865565499682847897347539055687521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanP4_exact : (q11EdgeS001G020082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G020082F04AtanP4 = N3.frac (6674376085244320327125780109507634090143087503379865565499682847897347539055687521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_437719b4f5505f37
  have hBridge2 : q11EdgeS001G020082F04AtanP3 = N3.frac (23351135603198289861367462721874491376385865931761046462887209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09947fcb9a5f555b
  have hBridge3 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge10 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23351135603198289861367462721874491376385865931761046462887209 : Int) * (285826616686263598969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6674376085244320327125780109507634090143087503379865565499682847897347539055687521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F04AtanP3 * (q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (6674376085244320327125780109507634090143087503379865565499682847897347539055687521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6674376085244320327125780109507634090143087503379865565499682847897347539055687521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6674376085244320327125780109507634090143087503379865565499682847897347539055687521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F04AtanP3 * (q11EdgeS001G020082F04AtanDown ^ 2)) = q11EdgeS001G020082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04AtanDown ^ 2) 3 q11EdgeS001G020082F04AtanP3 q11EdgeS001G020082F04AtanP4 q11EdgeS001G020082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1844f4e840c42452 : q11EdgeS001G020082F04AtanP5 = N3.frac (1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanP5_exact : (q11EdgeS001G020082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G020082F04AtanP5 = N3.frac (1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1844f4e840c42452
  have hBridge2 : q11EdgeS001G020082F04AtanP4 = N3.frac (6674376085244320327125780109507634090143087503379865565499682847897347539055687521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_437719b4f5505f37
  have hBridge3 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge10 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6674376085244320327125780109507634090143087503379865565499682847897347539055687521 : Int) * (285826616686263598969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F04AtanP4 * (q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F04AtanP4 * (q11EdgeS001G020082F04AtanDown ^ 2)) = q11EdgeS001G020082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04AtanDown ^ 2) 4 q11EdgeS001G020082F04AtanP4 q11EdgeS001G020082F04AtanP5 q11EdgeS001G020082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d60c1ef829633a8f : q11EdgeS001G020082F04AtanP6 = N3.frac (545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanP6_exact : (q11EdgeS001G020082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G020082F04AtanP6 = N3.frac (545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d60c1ef829633a8f
  have hBridge2 : q11EdgeS001G020082F04AtanP5 = N3.frac (1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1844f4e840c42452
  have hBridge3 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16906407563 : Int) * (16906407563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (285826616686263598969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082F04AtanDown ^ 2) = (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanDown) := pow_two q11EdgeS001G020082F04AtanDown
  have hBridge10 : (q11EdgeS001G020082F04AtanDown ^ 2) = N3.frac (285826616686263598969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1907714334937092965454767138420297731644261562164904535368656191998948314490328136102190341870121765849 : Int) * (285826616686263598969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082F04AtanP5 * (q11EdgeS001G020082F04AtanDown ^ 2)) = N3.frac (545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082F04AtanP5 * (q11EdgeS001G020082F04AtanDown ^ 2)) = q11EdgeS001G020082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082F04AtanDown ^ 2) 5 q11EdgeS001G020082F04AtanP5 q11EdgeS001G020082F04AtanP6 q11EdgeS001G020082F04AtanP5_exact hBridge19
def q11EdgeS001G020082F04AtanSeries : QI := ⟨((2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Rat) / (45045 * 2 ^ 520)), ((2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082F04AtanShifted : QI := ⟨((2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Rat) / (45045 * 2 ^ 520)), ((2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082F04AtanPositive : QI := ⟨((4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G020082F04AtanValue : QI := ⟨((1710203750821 : Rat) / 1099511627776), ((1710203750823 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3353273857695de9 : q11EdgeS001G020082F04AtanSeries.lo = N3.frac (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c65534b0d7c0f385 : q11EdgeS001G020082F04AtanSeries.hi = N3.frac (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanSeries_exact : atser q11EdgeS001G020082F04AtanRatio = q11EdgeS001G020082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082F04AtanRatio q11EdgeS001G020082F04AtanDown q11EdgeS001G020082F04AtanUp q11EdgeS001G020082F04AtanH0 q11EdgeS001G020082F04AtanP6 q11EdgeS001G020082F04AtanSeries
    q11EdgeS001G020082F04AtanDown_exact q11EdgeS001G020082F04AtanUp_exact q11EdgeS001G020082F04AtanH0_exact q11EdgeS001G020082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F04AtanDown = N3.frac (16906407563) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082F04AtanUp = N3.frac (4226601891) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G020082F04AtanH0 = N3.frac (8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38d3b14b139f3f64
  have hBridge7 : q11EdgeS001G020082F04AtanP6 = N3.frac (545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d60c1ef829633a8f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16906407563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16906407563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16906407563 : Int) * (8946790774736254632270112694900817428971495116668170914229505619032141323122815752069136137629643755128432469203077194198013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (151258091218579644645305217123933491316045900351856332105706338115355990805328399008637176096098418074699050733669668858862106702772319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanH0) = N3.frac (151258091218579644645305217123933491316045900351856332105706338115355990805328399008637176096098418074699050733669668858862106702772319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16906407563 : Int) * (545275533958954760492022704930198572538502312811166194975152821332910421808079188436825535227870819416226289985796255809681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9218650411242536094357186259799626533856739610003691949577856255663504496057630125891249376487998149765495393935296981797873547017403 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanP6) = N3.frac (9218650411242536094357186259799626533856739610003691949577856255663504496057630125891249376487998149765495393935296981797873547017403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9218650411242536094357186259799626533856739610003691949577856255663504496057630125891249376487998149765495393935296981797873547017403 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9218650411242536094357186259799626533856739610003691949577856255663504496057630125891249376487998149765495393935296981797873547017403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanP6) / (13 : Rat)) = N3.frac (9218650411242536094357186259799626533856739610003691949577856255663504496057630125891249376487998149765495393935296981797873547017403) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((151258091218579644645305217123933491316045900351856332105706338115355990805328399008637176096098418074699050733669668858862106702772319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9218650411242536094357186259799626533856739610003691949577856255663504496057630125891249376487998149765495393935296981797873547017403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanH0) - ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanP6) / (13 : Rat))) = N3.frac (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((151258091218579644645305217123933491316045900351856332105706338115355990805328399008637176096098418074699050733669668858862106702772319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9218650411242536094357186259799626533856739610003691949577856255663504496057630125891249376487998149765495393935296981797873547017403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2377177554696954629007233631595567702073329667949342347660212549981260250409458872437650065435518636574157066586869026155547690576013451816005395631469280149267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanH0) + ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanP6) / (13 : Rat))) = N3.frac (2377177554696954629007233631595567702073329667949342347660212549981260250409458872437650065435518636574157066586869026155547690576013451816005395631469280149267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4226601891 : Int) * 1099511627776 - (16906407563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G020082F04AtanUp - q11EdgeS001G020082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2377177554696954629007233631595567702073329667949342347660212549981260250409458872437650065435518636574157066586869026155547690576013451816005395631469280149267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanH0) + ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F04AtanUp - q11EdgeS001G020082F04AtanDown)) = N3.frac (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082F04AtanSeries.lo = N3.frac (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3353273857695de9
  have hBridge52 : q11EdgeS001G020082F04AtanSeries.hi = N3.frac (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c65534b0d7c0f385
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanH0) - ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanP6) / (13 : Rat))) = q11EdgeS001G020082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanH0) + ((q11EdgeS001G020082F04AtanDown * q11EdgeS001G020082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G020082F04AtanUp - q11EdgeS001G020082F04AtanDown)) = q11EdgeS001G020082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f5c6b7e676447d3 : q11EdgeS001G020082F04AtanShifted.lo = N3.frac (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e47f1fb58095644 : q11EdgeS001G020082F04AtanShifted.hi = N3.frac (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanShifted_exact : atanS q11EdgeS001G020082F04AtanReduced = q11EdgeS001G020082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082F04AtanReduced q11EdgeS001G020082F04AtanRatio q11EdgeS001G020082F04AtanIndex q11EdgeS001G020082F04AtanSeries q11EdgeS001G020082F04AtanShifted
    q11EdgeS001G020082F04AtanIndex_exact q11EdgeS001G020082F04AtanRatio_exact q11EdgeS001G020082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F04AtanSeries.lo = N3.frac (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3353273857695de9
  have hBridge5 : q11EdgeS001G020082F04AtanSeries.hi = N3.frac (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c65534b0d7c0f385
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082F04AtanSeries.lo) = N3.frac (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082F04AtanSeries.hi) = N3.frac (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082F04AtanShifted.lo = N3.frac (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5c6b7e676447d3
  have hBridge17 : q11EdgeS001G020082F04AtanShifted.hi = N3.frac (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e47f1fb58095644
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082F04AtanSeries.lo) = q11EdgeS001G020082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082F04AtanSeries.hi) = q11EdgeS001G020082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_da11e310400ffd5e : q11EdgeS001G020082F04AtanPositive.lo = N3.frac (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5a32f284b7015b7 : q11EdgeS001G020082F04AtanPositive.hi = N3.frac (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082F04AtanPositive_exact : atanP q11EdgeS001G020082F04AtanMagnitude = q11EdgeS001G020082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082F04AtanMagnitude q11EdgeS001G020082F04AtanReduced q11EdgeS001G020082F04AtanShifted q11EdgeS001G020082F04AtanPositive
    q11EdgeS001G020082F04AtanReduced_exact q11EdgeS001G020082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F04AtanMagnitude = N3.frac (34578897925315197515741) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (1 : Int) * 531695096850000000000 < (34578897925315197515741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34047202828465197515740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082F04AtanShifted.lo = N3.frac (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5c6b7e676447d3
  have hBridge24 : q11EdgeS001G020082F04AtanShifted.hi = N3.frac (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e47f1fb58095644
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2377177554837573792456217501658151749289362844191787950996556175471710975655783742412786407793837824986652062427763430267911451904338905880478936443091121127187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F04AtanShifted.hi) = N3.frac (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2377177554696954629007169746348217791298195772648561936248332922775762924824248297893798317349360957197384640228689964328369815692933480207921536367788449546477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F04AtanShifted.lo) = N3.frac (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082F04AtanPositive.lo = N3.frac (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da11e310400ffd5e
  have hBridge46 : q11EdgeS001G020082F04AtanPositive.hi = N3.frac (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5a32f284b7015b7
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082F04AtanShifted.hi) = q11EdgeS001G020082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082F04AtanShifted.lo) = q11EdgeS001G020082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082F04AtanValue_exact : atanI q11EdgeS001G020082F04AtanArgument = q11EdgeS001G020082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082F04AtanArgument q11EdgeS001G020082F04AtanMagnitude q11EdgeS001G020082F04AtanPositive q11EdgeS001G020082F04AtanValue
    q11EdgeS001G020082F04AtanMagnitude_exact q11EdgeS001G020082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F04AtanArgument = N3.frac (34578897925315197515741) (531695096850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (531695096850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531695096849999999999 rfl
  have hInt7 : (0 : Int) * 531695096850000000000 ≤ (34578897925315197515741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34578897925315197515741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082F04AtanPositive.lo = N3.frac (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da11e310400ffd5e
  have hBridge10 : q11EdgeS001G020082F04AtanPositive.hi = N3.frac (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5a32f284b7015b7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1710203750821 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 437990904402457809371327382702289310404162746073485412703966027520582539042833263214000388133449476462406405555965590484810771653365238289560716233543399360112748749737951232 rfl
  have hInt13 : (4586933532100379304809134254792551589478359347893200879528824543652705213070068234604729261290735873598828970576238339099408982208150892464742918236148649512764004362688968057 : Int) * 1099511627776 < ((1710203750821 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2511006694251176401323555215169694765827810073206711656141531165997224398138138043280337638042957578714827408174553277487393054768822912312182954271725439039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G020082F04AtanPositive.lo) = N3.frac (1710203750821) 1099511627776 := root129_rdn_cert (1710203750821 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1710203750823 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 437990920616083330129693468617281864679589386228787787749384080019220588764728980945591573818714967725466857071317930711775955497721362072607787195877025465878453218101428223 rfl
  have hInt17 : (4586933532103061402515397029866774006251574954111153215047241473573537580609416254410952559786693160623497076078043864249935456532910920613360906821600171617638681882695780999 : Int) * 1099511627776 ≤ (1710203750823 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2511006678037550880565189129254702211552383433051409281096113113498586348416242325548746452357692087451766956659200937260427870924466788529135883309391812934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G020082F04AtanPositive.hi) = N3.frac (1710203750823) 1099511627776 := root129_rup_cert (1710203750823 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082F04AtanValue.lo = N3.frac (1710203750821) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082F04AtanValue.hi = N3.frac (1710203750823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710203750821 : Int) * 1099511627776 = (1710203750821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082F04AtanPositive.lo) = q11EdgeS001G020082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710203750823 : Int) * 1099511627776 = (1710203750823 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082F04AtanPositive.hi) = q11EdgeS001G020082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082F04 : EV := ⟨⟨((3625692373385 : Rat) / 549755813888), ((3625692373501 : Rat) / 549755813888)⟩, ⟨((2124003460743 : Rat) / 1099511627776), ((4248006921553 : Rat) / 2199023255552)⟩, ⟨((1710203750821 : Rat) / 1099511627776), ((1710203750823 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082F04AtU_exact : edge q11EdgeS001G020082F04U q11EdgeS001G020082Y = q11EdgeS001G020082F04 := by
  refine q11Edge082_exact q11EdgeS001G020082F04U q11EdgeS001G020082Y q11EdgeS001G020082F04LogArgument q11EdgeS001G020082F04AtanArgument q11EdgeS001G020082F04LogValue q11EdgeS001G020082F04AtanValue q11EdgeS001G020082F04
    q11EdgeS001G020082F04LogArgument_exact q11EdgeS001G020082F04AtanArgument_exact q11EdgeS001G020082F04LogValue_exact q11EdgeS001G020082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082F04U = N3.frac (34578897925315197515741) (5010781627963400045000) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (5010781627963400045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010781627963400044999 rfl
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (34578897925315197515741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34578897925315197515741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082F04LogValue.lo = N3.frac (2124003460743) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G020082F04LogValue.hi = N3.frac (4248006921553) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124003460743 : Int) * (1099511627776 : Int) = (2124003460743 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.lo) = N3.frac (2124003460743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248006921553 : Int) * (2199023255552 : Int) = (4248006921553 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.hi) = N3.frac (4248006921553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082F04AtanValue.lo = N3.frac (1710203750821) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082F04AtanValue.hi = N3.frac (1710203750823) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124003460743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024491832967 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024491832967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34578897925315197515741 : Int) * (1024491832967 : Int) * (5509412664192113223229421649920000 : Int) = (35425798517484960174123141925233547 : Int) * 5010781627963400045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.lo) - (1 : Rat))) = N3.frac (35425798517484960174123141925233547) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1710203750821 : Int) * (8608457287800176911295971328 : Int) = (1420792107696882596896640625 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082F04AtanValue.lo) = N3.frac (1420792107696882596896640625) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35425798517484960174123141925233547 : Int) * 8608457287800176911295971328 + (1420792107696882596896640625 : Int) * 5509412664192113223229421649920000) * (5509412664192113223229421649920000 : Int) = (36335105466410965036136991925233547 : Int) * 5509412664192113223229421649920000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F04AtanValue.lo)) = N3.frac (36335105466410965036136991925233547) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248006921553 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048983666001 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048983666001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34578897925315197515741 : Int) * (2048983666001 : Int) * (11018825328384226446458843299840000 : Int) = (70851597037286706509242402084021741 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.hi) - (1 : Rat))) = N3.frac (70851597037286706509242402084021741) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1710203750823 : Int) * (8608457287800176911295971328 : Int) = (1420792107698544144074296875 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082F04AtanValue.hi) = N3.frac (1420792107698544144074296875) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70851597037286706509242402084021741 : Int) * 8608457287800176911295971328 + (1420792107698544144074296875 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (72670210935140843013657502084021741 : Int) * 11018825328384226446458843299840000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F04AtanValue.hi)) = N3.frac (72670210935140843013657502084021741) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5509412664192113223229421649920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7251384746770 : Int) * 5509412664192113223229421649920000 ≤ (36335105466410965036136991925233547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1997867599358462123010560173801472 rfl
  have hInt80 : (36335105466410965036136991925233547 : Int) * 1099511627776 < ((7251384746770 : Int)+1) * 5509412664192113223229421649920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3511545064833651100218861476118527 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F04AtanValue.lo))) = N3.frac (7251384746770) 1099511627776 := root129_rdn_cert (7251384746770 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7251384747002 : Int)-1) * 11018825328384226446458843299840000 < (72670210935140843013657502084021741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8318827193384821587474383703638015 rfl
  have hInt84 : (72670210935140843013657502084021741 : Int) * 1099511627776 ≤ (7251384747002 : Int) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2699998134999404858984459596201984 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F04AtanValue.hi))) = N3.frac (7251384747002) 1099511627776 := root129_rup_cert (7251384747002 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082F04.g.lo = N3.frac (3625692373385) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7251384746770 : Int) * 549755813888 = (3625692373385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F04AtanValue.lo))) = q11EdgeS001G020082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082F04.g.hi = N3.frac (3625692373501) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7251384747002 : Int) * 549755813888 = (3625692373501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082F04AtanValue.hi))) = q11EdgeS001G020082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082F04.l.lo = N3.frac (2124003460743) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124003460743 : Int) * 1099511627776 = (2124003460743 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.lo) = q11EdgeS001G020082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082F04.l.hi = N3.frac (4248006921553) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248006921553 : Int) * 2199023255552 = (4248006921553 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082F04LogValue.hi) = q11EdgeS001G020082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082F04.a.lo = N3.frac (1710203750821) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1710203750821 : Int) * 1099511627776 = (1710203750821 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082F04AtanValue.lo = q11EdgeS001G020082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082F04.a.hi = N3.frac (1710203750823) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1710203750823 : Int) * 1099511627776 = (1710203750823 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082F04AtanValue.hi = q11EdgeS001G020082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082F04_exact : edge (q11EdgeS001G020082X + frequencyEdge 4) q11EdgeS001G020082Y = q11EdgeS001G020082F04 := by
  rw [q11EdgeS001G020082F04U_exact]
  exact q11EdgeS001G020082F04AtU_exact

end Li2Lean.P0.Q11Data
end
