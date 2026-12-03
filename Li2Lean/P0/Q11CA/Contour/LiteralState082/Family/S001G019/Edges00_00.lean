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
def q11EdgeS001G019082P00U : Rat := ((673614178031960323719 : Rat) / 313151729055571405000)
def q11EdgeS001G019082P00LogArgument : Rat := ((454824102202024164932353888256223273990961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082P00AtanArgument : Rat := ((673614178031960323719 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082P00U_exact : q11EdgeS001G019082X - pinnedEdge 0 = q11EdgeS001G019082P00U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (8 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (673614178031960323719 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 0) = N3.frac (673614178031960323719) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P00U = N3.frac (673614178031960323719) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673614178031960323719 : Int) * 313151729055571405000 = (673614178031960323719 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 0) = q11EdgeS001G019082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P00LogArgument_exact : q11EdgeS001G019082P00U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P00LogArgument := by
  have hBridge1 : q11EdgeS001G019082P00U = N3.frac (673614178031960323719) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673614178031960323719 : Int) * (673614178031960323719 : Int) * (98064005410494004120506671053674025000000 : Int) = (453756060845673538382197638256223273990961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082P00U * q11EdgeS001G019082P00U) = N3.frac (453756060845673538382197638256223273990961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00U ^ 2) = (q11EdgeS001G019082P00U * q11EdgeS001G019082P00U) := pow_two q11EdgeS001G019082P00U
  have hBridge8 : (q11EdgeS001G019082P00U ^ 2) = N3.frac (453756060845673538382197638256223273990961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((453756060845673538382197638256223273990961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (454824102202024164932353888256223273990961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P00U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (454824102202024164932353888256223273990961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P00LogArgument = N3.frac (454824102202024164932353888256223273990961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454824102202024164932353888256223273990961 : Int) * 98064005410494004120506671053674025000000 = (454824102202024164932353888256223273990961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082P00U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P00AtanArgument_exact : q11EdgeS001G019082P00U / q11EdgeS001G019082Y = q11EdgeS001G019082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P00U = N3.frac (673614178031960323719) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673614178031960323719 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (673614178031960323719 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P00U / q11EdgeS001G019082Y) = N3.frac (673614178031960323719) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P00AtanArgument = N3.frac (673614178031960323719) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673614178031960323719 : Int) * 32680902012500000000 = (673614178031960323719 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082P00U / q11EdgeS001G019082Y) = q11EdgeS001G019082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P00LogK : Int := 2
def q11EdgeS001G019082P00LogDown : Rat := ((1274892828593 : Rat) / 1099511627776)
def q11EdgeS001G019082P00LogUp : Rat := ((637446414297 : Rat) / 549755813888)
def q11EdgeS001G019082P00LogY : Rat := ((175381200817 : Rat) / 2374404456369)
theorem q11EdgeS001G019082P00LogK_exact : logRed q11EdgeS001G019082P00LogArgument = q11EdgeS001G019082P00LogK := by
  have hBridge1 : q11EdgeS001G019082P00LogArgument = N3.frac (454824102202024164932353888256223273990961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41196217800569248563995164194997095954641 : Int) * 454824102202024164932353888256223273990961 + (-191069421413393254798159516297790360412652 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P00LogArgument.num = (454824102202024164932353888256223273990961 : Int) ∧ q11EdgeS001G019082P00LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (41196217800569248563995164194997095954641) (-191069421413393254798159516297790360412652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454824102202024164932353888256223273990961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454824102202024164932353888256223273990961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454824102202024164932353888256223273990961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454824102202024164932353888256223273990961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (454824102202024164932353888256223273990961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P00LogArgument / pow2z (2 : Int)) = N3.frac (454824102202024164932353888256223273990961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (392256021641976016482026684214696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392256021641976016482026684214696099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454824102202024164932353888256223273990961 : Int) * 3 ≤ (4 : Int) * 392256021641976016482026684214696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204551779961831571131045072090114578027117 rfl
  have hBridge42 : (q11EdgeS001G019082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (392256021641976016482026684214696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392256021641976016482026684214696099999999 rfl
  have hInt45 : (2 : Int) * 392256021641976016482026684214696100000000 ≤ (454824102202024164932353888256223273990961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579960263322120461833008296339277621972883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G019082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454824102202024164932353888256223273990961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G019082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G019082P00LogDown_exact : rdn (q11EdgeS001G019082P00LogArgument / pow2z q11EdgeS001G019082P00LogK) = q11EdgeS001G019082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogArgument = N3.frac (454824102202024164932353888256223273990961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454824102202024164932353888256223273990961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (454824102202024164932353888256223273990961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P00LogArgument / pow2z q11EdgeS001G019082P00LogK) = N3.frac (454824102202024164932353888256223273990961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392256021641976016482026684214696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274892828593 : Int) * 392256021641976016482026684214696100000000 ≤ (454824102202024164932353888256223273990961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129547592222132220104168319011985720532736 rfl
  have hInt18 : (454824102202024164932353888256223273990961 : Int) * 1099511627776 < ((1274892828593 : Int)+1) * 392256021641976016482026684214696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262708429419843796377858365202710379467263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P00LogArgument / pow2z q11EdgeS001G019082P00LogK)) = N3.frac (1274892828593) 1099511627776 := root129_rdn_cert (1274892828593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P00LogDown = N3.frac (1274892828593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274892828593 : Int) * 1099511627776 = (1274892828593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P00LogArgument / pow2z q11EdgeS001G019082P00LogK)) = q11EdgeS001G019082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P00LogUp_exact : rup (q11EdgeS001G019082P00LogArgument / pow2z q11EdgeS001G019082P00LogK) = q11EdgeS001G019082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogArgument = N3.frac (454824102202024164932353888256223273990961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454824102202024164932353888256223273990961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (454824102202024164932353888256223273990961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P00LogArgument / pow2z q11EdgeS001G019082P00LogK) = N3.frac (454824102202024164932353888256223273990961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392256021641976016482026684214696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274892828594 : Int)-1) * 392256021641976016482026684214696100000000 < (454824102202024164932353888256223273990961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129547592222132220104168319011985720532735 rfl
  have hInt18 : (454824102202024164932353888256223273990961 : Int) * 1099511627776 ≤ (1274892828594 : Int) * 392256021641976016482026684214696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262708429419843796377858365202710379467264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P00LogArgument / pow2z q11EdgeS001G019082P00LogK)) = N3.frac (1274892828594) 1099511627776 := root129_rup_cert (1274892828594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P00LogUp = N3.frac (637446414297) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274892828594 : Int) * 549755813888 = (637446414297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P00LogArgument / pow2z q11EdgeS001G019082P00LogK)) = q11EdgeS001G019082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P00LogY_exact : logCoordinate q11EdgeS001G019082P00LogDown = q11EdgeS001G019082P00LogY := by
  have hBridge1 : q11EdgeS001G019082P00LogDown = N3.frac (1274892828593) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1274892828593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (175381200817 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P00LogDown - (1 : Rat)) = N3.frac (175381200817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1274892828593 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2374404456369 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P00LogDown + (1 : Rat)) = N3.frac (2374404456369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175381200817 : Int) * 1099511627776 * (2374404456369 : Int) = (175381200817 : Int) * 1099511627776 * (2374404456369 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P00LogDown - (1 : Rat)) / (q11EdgeS001G019082P00LogDown + (1 : Rat))) = N3.frac (175381200817) (2374404456369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P00LogDown = ((q11EdgeS001G019082P00LogDown - (1 : Rat)) / (q11EdgeS001G019082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P00LogDown = N3.frac (175381200817) (2374404456369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt23 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175381200817 : Int) * 2374404456369 = (175381200817 : Int) * 2374404456369 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P00LogDown = q11EdgeS001G019082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P00LogH0 : Rat := ((81364625641005317149439324891031263640186831244115642700730373355071182477759118891524451446148723402169614580264924745418596 : Rat) / 81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755)
def q11EdgeS001G019082P00LogH1 : Rat := ((4817682469661209307049344967286484958183088960237010213814181438546776836871976874019366371784373969 : Rat) / 14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955)
def q11EdgeS001G019082P00LogH2 : Rat := ((513040308958837597791012772306002496618557290693236670659916772877190215456 : Rat) / 2555201522383370120837072647820387777270300131889103383160429977972545927155)
def q11EdgeS001G019082P00LogH3 : Rat := ((13004536740573728418675523083402678204487336121045 : Rat) / 90645397088020831883200620028654450002075041230071)
def q11EdgeS001G019082P00LogH4 : Rat := ((769044306630552427216212 : Rat) / 6890640194074958963478419)
def q11EdgeS001G019082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P00LogP1 : Rat := ((30758565600012881467489 : Rat) / 5637796522424966424664161)
def q11EdgeS001G019082P00LogP2 : Rat := ((946089357770295790925569513489004670163965121 : Rat) / 31784749628267044946057360269787924026701637833921)
def q11EdgeS001G019082P00LogP3 : Rat := ((29100351574451699835891821552772356290851502091008123885005491451169 : Rat) / 179195950920392190292470029847144077886488580677937120377484699753918805281)
def q11EdgeS001G019082P00LogP4 : Rat := ((895085072886210748666512597268879209973381633530189076902180401828080465799114700904544641 : Rat) / 1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241)
def q11EdgeS001G019082P00LogP5 : Rat := ((27531532931962824657550313165476552050567161246508220422366869515557511287039987324384282950751633450685390676449 : Rat) / 5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801)
def q11EdgeS001G019082P00LogP6 : Rat := ((846830461756693525536944254775637023426607401288932065972238979617057896173255239201596202893417715037833638237593590299165941511466561 : Rat) / 32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961)
theorem q11EdgeS001G019082P00LogH6_exact : hsum (q11EdgeS001G019082P00LogY ^ 2) 6 0 = q11EdgeS001G019082P00LogH6 := by
  have hBridge1 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt2 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge6 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge8 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P00LogH5_exact : hsum (q11EdgeS001G019082P00LogY ^ 2) 5 1 = q11EdgeS001G019082P00LogH5 := by
  have hBridge1 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt2 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge6 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge8 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30758565600012881467489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5637796522424966424664161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH6)) = q11EdgeS001G019082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 5 0 q11EdgeS001G019082P00LogH6 q11EdgeS001G019082P00LogH5 q11EdgeS001G019082P00LogH6_exact hBridge32
theorem q11EdgeS001G019082P00LogH4_exact : hsum (q11EdgeS001G019082P00LogY ^ 2) 4 2 = q11EdgeS001G019082P00LogH4 := by
  have hBridge1 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt2 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge6 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge8 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogH4 = N3.frac (769044306630552427216212) (6890640194074958963478419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62015761746674630671305771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30758565600012881467489 : Int) * (1 : Int) * (62015761746674630671305771 : Int) = (30758565600012881467489 : Int) * 5637796522424966424664161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH5) = N3.frac (30758565600012881467489) (62015761746674630671305771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62015761746674630671305771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6890640194074958963478419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62015761746674630671305771 + (30758565600012881467489 : Int) * 9) * (6890640194074958963478419 : Int) = (769044306630552427216212 : Int) * 9 * 62015761746674630671305771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH5)) = N3.frac (769044306630552427216212) (6890640194074958963478419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6890640194074958963478419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6890640194074958963478419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (769044306630552427216212 : Int) * 6890640194074958963478419 = (769044306630552427216212 : Int) * 6890640194074958963478419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH5)) = q11EdgeS001G019082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 4 1 q11EdgeS001G019082P00LogH5 q11EdgeS001G019082P00LogH4 q11EdgeS001G019082P00LogH5_exact hBridge32
theorem q11EdgeS001G019082P00LogH3_exact : hsum (q11EdgeS001G019082P00LogY ^ 2) 3 3 = q11EdgeS001G019082P00LogH3 := by
  have hBridge1 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt2 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge6 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge8 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogH3 = N3.frac (13004536740573728418675523083402678204487336121045) (90645397088020831883200620028654450002075041230071) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P00LogH4 = N3.frac (769044306630552427216212) (6890640194074958963478419) := rfl
  have hInt19 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6890640194074958963478419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12949342441145833126171517146950635714582148747153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30758565600012881467489 : Int) * (769044306630552427216212 : Int) * (12949342441145833126171517146950635714582148747153 : Int) = (7884899918270756072000848064577498557883910556 : Int) * 5637796522424966424664161 * 6890640194074958963478419 := rfl
  have hBridge23 : ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH4) = N3.frac (7884899918270756072000848064577498557883910556) (12949342441145833126171517146950635714582148747153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12949342441145833126171517146950635714582148747153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90645397088020831883200620028654450002075041230071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12949342441145833126171517146950635714582148747153 + (7884899918270756072000848064577498557883910556 : Int) * 7) * (90645397088020831883200620028654450002075041230071 : Int) = (13004536740573728418675523083402678204487336121045 : Int) * 7 * 12949342441145833126171517146950635714582148747153 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH4)) = N3.frac (13004536740573728418675523083402678204487336121045) (90645397088020831883200620028654450002075041230071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90645397088020831883200620028654450002075041230071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90645397088020831883200620028654450002075041230071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13004536740573728418675523083402678204487336121045 : Int) * 90645397088020831883200620028654450002075041230071 = (13004536740573728418675523083402678204487336121045 : Int) * 90645397088020831883200620028654450002075041230071 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH4)) = q11EdgeS001G019082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 3 2 q11EdgeS001G019082P00LogH4 q11EdgeS001G019082P00LogH3 q11EdgeS001G019082P00LogH4_exact hBridge32
theorem q11EdgeS001G019082P00LogH2_exact : hsum (q11EdgeS001G019082P00LogY ^ 2) 2 4 = q11EdgeS001G019082P00LogH2 := by
  have hBridge1 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt2 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge6 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge8 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogH2 = N3.frac (513040308958837597791012772306002496618557290693236670659916772877190215456) (2555201522383370120837072647820387777270300131889103383160429977972545927155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P00LogH3 = N3.frac (13004536740573728418675523083402678204487336121045) (90645397088020831883200620028654450002075041230071) := rfl
  have hInt19 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90645397088020831883200620028654450002075041230071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (511040304476674024167414529564077555454060026377820676632085995594509185431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30758565600012881467489 : Int) * (13004536740573728418675523083402678204487336121045 : Int) * (511040304476674024167414529564077555454060026377820676632085995594509185431 : Int) = (400000896432714724719648548384988232899452863083198805566155456536206005 : Int) * 5637796522424966424664161 * 90645397088020831883200620028654450002075041230071 := rfl
  have hBridge23 : ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH3) = N3.frac (400000896432714724719648548384988232899452863083198805566155456536206005) (511040304476674024167414529564077555454060026377820676632085995594509185431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (511040304476674024167414529564077555454060026377820676632085995594509185431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2555201522383370120837072647820387777270300131889103383160429977972545927155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 511040304476674024167414529564077555454060026377820676632085995594509185431 + (400000896432714724719648548384988232899452863083198805566155456536206005 : Int) * 5) * (2555201522383370120837072647820387777270300131889103383160429977972545927155 : Int) = (513040308958837597791012772306002496618557290693236670659916772877190215456 : Int) * 5 * 511040304476674024167414529564077555454060026377820676632085995594509185431 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH3)) = N3.frac (513040308958837597791012772306002496618557290693236670659916772877190215456) (2555201522383370120837072647820387777270300131889103383160429977972545927155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2555201522383370120837072647820387777270300131889103383160429977972545927155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2555201522383370120837072647820387777270300131889103383160429977972545927155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (513040308958837597791012772306002496618557290693236670659916772877190215456 : Int) * 2555201522383370120837072647820387777270300131889103383160429977972545927155 = (513040308958837597791012772306002496618557290693236670659916772877190215456 : Int) * 2555201522383370120837072647820387777270300131889103383160429977972545927155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH3)) = q11EdgeS001G019082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 2 3 q11EdgeS001G019082P00LogH3 q11EdgeS001G019082P00LogH2 q11EdgeS001G019082P00LogH3_exact hBridge32
theorem q11EdgeS001G019082P00LogH1_exact : hsum (q11EdgeS001G019082P00LogY ^ 2) 1 5 = q11EdgeS001G019082P00LogH1 := by
  have hBridge1 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt2 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge6 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge8 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogH1 = N3.frac (4817682469661209307049344967286484958183088960237010213814181438546776836871976874019366371784373969) (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P00LogH2 = N3.frac (513040308958837597791012772306002496618557290693236670659916772877190215456) (2555201522383370120837072647820387777270300131889103383160429977972545927155) := rfl
  have hInt19 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2555201522383370120837072647820387777270300131889103383160429977972545927155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30758565600012881467489 : Int) * (513040308958837597791012772306002496618557290693236670659916772877190215456 : Int) * (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 : Int) = (15780383998561282663461681229367216855248516133865934388992794199528644303866773236350065369309984 : Int) * 5637796522424966424664161 * 2555201522383370120837072647820387777270300131889103383160429977972545927155 := rfl
  have hBridge23 : ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH2) = N3.frac (15780383998561282663461681229367216855248516133865934388992794199528644303866773236350065369309984) (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 + (15780383998561282663461681229367216855248516133865934388992794199528644303866773236350065369309984 : Int) * 3) * (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 : Int) = (4817682469661209307049344967286484958183088960237010213814181438546776836871976874019366371784373969 : Int) * 3 * 14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH2)) = N3.frac (4817682469661209307049344967286484958183088960237010213814181438546776836871976874019366371784373969) (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4817682469661209307049344967286484958183088960237010213814181438546776836871976874019366371784373969 : Int) * 14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 = (4817682469661209307049344967286484958183088960237010213814181438546776836871976874019366371784373969 : Int) * 14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH2)) = q11EdgeS001G019082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 1 4 q11EdgeS001G019082P00LogH2 q11EdgeS001G019082P00LogH1 q11EdgeS001G019082P00LogH2_exact hBridge32
theorem q11EdgeS001G019082P00LogH0_exact : hsum (q11EdgeS001G019082P00LogY ^ 2) 0 6 = q11EdgeS001G019082P00LogH0 := by
  have hBridge1 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt2 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge6 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge8 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P00LogH0 = N3.frac (81364625641005317149439324891031263640186831244115642700730373355071182477759118891524451446148723402169614580264924745418596) (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P00LogH1 = N3.frac (4817682469661209307049344967286484958183088960237010213814181438546776836871976874019366371784373969) (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955) := rfl
  have hInt19 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30758565600012881467489 : Int) * (4817682469661209307049344967286484958183088960237010213814181438546776836871976874019366371784373969 : Int) * (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 : Int) = (148185002283106375066313085709844381935402645218623793194424413848647212322374987038437520843521496097093386700199891393841 : Int) * 5637796522424966424664161 * 14405706256987944073157649858171353223983521332309432838275565933041744577704330302349048919245191955 := rfl
  have hBridge23 : ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH1) = N3.frac (148185002283106375066313085709844381935402645218623793194424413848647212322374987038437520843521496097093386700199891393841) (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 + (148185002283106375066313085709844381935402645218623793194424413848647212322374987038437520843521496097093386700199891393841 : Int) * 1) * (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 : Int) = (81364625641005317149439324891031263640186831244115642700730373355071182477759118891524451446148723402169614580264924745418596 : Int) * 1 * 81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH1)) = N3.frac (81364625641005317149439324891031263640186831244115642700730373355071182477759118891524451446148723402169614580264924745418596) (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81364625641005317149439324891031263640186831244115642700730373355071182477759118891524451446148723402169614580264924745418596 : Int) * 81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 = (81364625641005317149439324891031263640186831244115642700730373355071182477759118891524451446148723402169614580264924745418596 : Int) * 81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P00LogY ^ 2) * q11EdgeS001G019082P00LogH1)) = q11EdgeS001G019082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 0 5 q11EdgeS001G019082P00LogH1 q11EdgeS001G019082P00LogH0 q11EdgeS001G019082P00LogH1_exact hBridge32
theorem q11EdgeS001G019082P00LogP0_exact : (q11EdgeS001G019082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P00LogP0 := by
  have hBridge1 : q11EdgeS001G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P00LogP1_exact : (q11EdgeS001G019082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P00LogP1 := by
  have hBridge1 : q11EdgeS001G019082P00LogP1 = N3.frac (30758565600012881467489) (5637796522424966424664161) := rfl
  have hBridge2 : q11EdgeS001G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt4 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge8 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge10 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30758565600012881467489 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 1 * 5637796522424966424664161 := rfl
  have hBridge15 : (q11EdgeS001G019082P00LogP0 * (q11EdgeS001G019082P00LogY ^ 2)) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30758565600012881467489 : Int) * 5637796522424966424664161 = (30758565600012881467489 : Int) * 5637796522424966424664161 := rfl
  have hBridge19 : (q11EdgeS001G019082P00LogP0 * (q11EdgeS001G019082P00LogY ^ 2)) = q11EdgeS001G019082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 0 q11EdgeS001G019082P00LogP0 q11EdgeS001G019082P00LogP1 q11EdgeS001G019082P00LogP0_exact hBridge19
theorem q11EdgeS001G019082P00LogP2_exact : (q11EdgeS001G019082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P00LogP2 := by
  have hBridge1 : q11EdgeS001G019082P00LogP2 = N3.frac (946089357770295790925569513489004670163965121) (31784749628267044946057360269787924026701637833921) := rfl
  have hBridge2 : q11EdgeS001G019082P00LogP1 = N3.frac (30758565600012881467489) (5637796522424966424664161) := rfl
  have hBridge3 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt4 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge8 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge10 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge9.trans hBridge8
  have hInt11 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31784749628267044946057360269787924026701637833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30758565600012881467489 : Int) * (30758565600012881467489 : Int) * (31784749628267044946057360269787924026701637833921 : Int) = (946089357770295790925569513489004670163965121 : Int) * 5637796522424966424664161 * 5637796522424966424664161 := rfl
  have hBridge15 : (q11EdgeS001G019082P00LogP1 * (q11EdgeS001G019082P00LogY ^ 2)) = N3.frac (946089357770295790925569513489004670163965121) (31784749628267044946057360269787924026701637833921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31784749628267044946057360269787924026701637833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31784749628267044946057360269787924026701637833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (946089357770295790925569513489004670163965121 : Int) * 31784749628267044946057360269787924026701637833921 = (946089357770295790925569513489004670163965121 : Int) * 31784749628267044946057360269787924026701637833921 := rfl
  have hBridge19 : (q11EdgeS001G019082P00LogP1 * (q11EdgeS001G019082P00LogY ^ 2)) = q11EdgeS001G019082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 1 q11EdgeS001G019082P00LogP1 q11EdgeS001G019082P00LogP2 q11EdgeS001G019082P00LogP1_exact hBridge19
theorem q11EdgeS001G019082P00LogP3_exact : (q11EdgeS001G019082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P00LogP3 := by
  have hBridge1 : q11EdgeS001G019082P00LogP3 = N3.frac (29100351574451699835891821552772356290851502091008123885005491451169) (179195950920392190292470029847144077886488580677937120377484699753918805281) := rfl
  have hBridge2 : q11EdgeS001G019082P00LogP2 = N3.frac (946089357770295790925569513489004670163965121) (31784749628267044946057360269787924026701637833921) := rfl
  have hBridge3 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt4 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge8 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge10 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge9.trans hBridge8
  have hInt11 : (31784749628267044946057360269787924026701637833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179195950920392190292470029847144077886488580677937120377484699753918805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (946089357770295790925569513489004670163965121 : Int) * (30758565600012881467489 : Int) * (179195950920392190292470029847144077886488580677937120377484699753918805281 : Int) = (29100351574451699835891821552772356290851502091008123885005491451169 : Int) * 31784749628267044946057360269787924026701637833921 * 5637796522424966424664161 := rfl
  have hBridge15 : (q11EdgeS001G019082P00LogP2 * (q11EdgeS001G019082P00LogY ^ 2)) = N3.frac (29100351574451699835891821552772356290851502091008123885005491451169) (179195950920392190292470029847144077886488580677937120377484699753918805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179195950920392190292470029847144077886488580677937120377484699753918805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179195950920392190292470029847144077886488580677937120377484699753918805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29100351574451699835891821552772356290851502091008123885005491451169 : Int) * 179195950920392190292470029847144077886488580677937120377484699753918805281 = (29100351574451699835891821552772356290851502091008123885005491451169 : Int) * 179195950920392190292470029847144077886488580677937120377484699753918805281 := rfl
  have hBridge19 : (q11EdgeS001G019082P00LogP2 * (q11EdgeS001G019082P00LogY ^ 2)) = q11EdgeS001G019082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 2 q11EdgeS001G019082P00LogP2 q11EdgeS001G019082P00LogP3 q11EdgeS001G019082P00LogP2_exact hBridge19
theorem q11EdgeS001G019082P00LogP4_exact : (q11EdgeS001G019082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P00LogP4 := by
  have hBridge1 : q11EdgeS001G019082P00LogP4 = N3.frac (895085072886210748666512597268879209973381633530189076902180401828080465799114700904544641) (1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241) := rfl
  have hBridge2 : q11EdgeS001G019082P00LogP3 = N3.frac (29100351574451699835891821552772356290851502091008123885005491451169) (179195950920392190292470029847144077886488580677937120377484699753918805281) := rfl
  have hBridge3 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt4 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge8 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge10 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge9.trans hBridge8
  have hInt11 : (179195950920392190292470029847144077886488580677937120377484699753918805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29100351574451699835891821552772356290851502091008123885005491451169 : Int) * (30758565600012881467489 : Int) * (1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241 : Int) = (895085072886210748666512597268879209973381633530189076902180401828080465799114700904544641 : Int) * 179195950920392190292470029847144077886488580677937120377484699753918805281 * 5637796522424966424664161 := rfl
  have hBridge15 : (q11EdgeS001G019082P00LogP3 * (q11EdgeS001G019082P00LogY ^ 2)) = N3.frac (895085072886210748666512597268879209973381633530189076902180401828080465799114700904544641) (1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (895085072886210748666512597268879209973381633530189076902180401828080465799114700904544641 : Int) * 1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241 = (895085072886210748666512597268879209973381633530189076902180401828080465799114700904544641 : Int) * 1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241 := rfl
  have hBridge19 : (q11EdgeS001G019082P00LogP3 * (q11EdgeS001G019082P00LogY ^ 2)) = q11EdgeS001G019082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 3 q11EdgeS001G019082P00LogP3 q11EdgeS001G019082P00LogP4 q11EdgeS001G019082P00LogP3_exact hBridge19
theorem q11EdgeS001G019082P00LogP5_exact : (q11EdgeS001G019082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P00LogP5 := by
  have hBridge1 : q11EdgeS001G019082P00LogP5 = N3.frac (27531532931962824657550313165476552050567161246508220422366869515557511287039987324384282950751633450685390676449) (5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801) := rfl
  have hBridge2 : q11EdgeS001G019082P00LogP4 = N3.frac (895085072886210748666512597268879209973381633530189076902180401828080465799114700904544641) (1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241) := rfl
  have hBridge3 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt4 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge8 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge10 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge9.trans hBridge8
  have hInt11 : (1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (895085072886210748666512597268879209973381633530189076902180401828080465799114700904544641 : Int) * (30758565600012881467489 : Int) * (5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801 : Int) = (27531532931962824657550313165476552050567161246508220422366869515557511287039987324384282950751633450685390676449 : Int) * 1010270308931622051883783236806822174149493703824297887359585143356174295059784203021881352778234241 * 5637796522424966424664161 := rfl
  have hBridge15 : (q11EdgeS001G019082P00LogP4 * (q11EdgeS001G019082P00LogY ^ 2)) = N3.frac (27531532931962824657550313165476552050567161246508220422366869515557511287039987324384282950751633450685390676449) (5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27531532931962824657550313165476552050567161246508220422366869515557511287039987324384282950751633450685390676449 : Int) * 5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801 = (27531532931962824657550313165476552050567161246508220422366869515557511287039987324384282950751633450685390676449 : Int) * 5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801 := rfl
  have hBridge19 : (q11EdgeS001G019082P00LogP4 * (q11EdgeS001G019082P00LogY ^ 2)) = q11EdgeS001G019082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 4 q11EdgeS001G019082P00LogP4 q11EdgeS001G019082P00LogP5 q11EdgeS001G019082P00LogP4_exact hBridge19
theorem q11EdgeS001G019082P00LogP6_exact : (q11EdgeS001G019082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P00LogP6 := by
  have hBridge1 : q11EdgeS001G019082P00LogP6 = N3.frac (846830461756693525536944254775637023426607401288932065972238979617057896173255239201596202893417715037833638237593590299165941511466561) (32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961) := rfl
  have hBridge2 : q11EdgeS001G019082P00LogP5 = N3.frac (27531532931962824657550313165476552050567161246508220422366869515557511287039987324384282950751633450685390676449) (5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801) := rfl
  have hBridge3 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hInt4 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge8 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge10 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge9.trans hBridge8
  have hInt11 : (5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27531532931962824657550313165476552050567161246508220422366869515557511287039987324384282950751633450685390676449 : Int) * (30758565600012881467489 : Int) * (32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961 : Int) = (846830461756693525536944254775637023426607401288932065972238979617057896173255239201596202893417715037833638237593590299165941511466561 : Int) * 5695698434403895301059925503230333298630619667974596131177845769903918057576083338756162015540884289516774213574669015736801 * 5637796522424966424664161 := rfl
  have hBridge15 : (q11EdgeS001G019082P00LogP5 * (q11EdgeS001G019082P00LogY ^ 2)) = N3.frac (846830461756693525536944254775637023426607401288932065972238979617057896173255239201596202893417715037833638237593590299165941511466561) (32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (846830461756693525536944254775637023426607401288932065972238979617057896173255239201596202893417715037833638237593590299165941511466561 : Int) * 32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961 = (846830461756693525536944254775637023426607401288932065972238979617057896173255239201596202893417715037833638237593590299165941511466561 : Int) * 32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961 := rfl
  have hBridge19 : (q11EdgeS001G019082P00LogP5 * (q11EdgeS001G019082P00LogY ^ 2)) = q11EdgeS001G019082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00LogY ^ 2) 5 q11EdgeS001G019082P00LogP5 q11EdgeS001G019082P00LogP6 q11EdgeS001G019082P00LogP5_exact hBridge19
def q11EdgeS001G019082P00LogPositive : QI := ⟨((421742526573 : Rat) / 274877906944), ((843485053147 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P00LogPositive_exact : logPos q11EdgeS001G019082P00LogArgument q11EdgeS001G019082P00LogK = q11EdgeS001G019082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P00LogArgument q11EdgeS001G019082P00LogK q11EdgeS001G019082P00LogDown q11EdgeS001G019082P00LogUp q11EdgeS001G019082P00LogY q11EdgeS001G019082P00LogH0 q11EdgeS001G019082P00LogP6 q11EdgeS001G019082P00LogPositive
    q11EdgeS001G019082P00LogDown_exact q11EdgeS001G019082P00LogUp_exact q11EdgeS001G019082P00LogY_exact q11EdgeS001G019082P00LogH0_exact q11EdgeS001G019082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P00LogDown = N3.frac (1274892828593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082P00LogUp = N3.frac (637446414297) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082P00LogY = N3.frac (175381200817) (2374404456369) := rfl
  have hBridge7 : q11EdgeS001G019082P00LogH0 = N3.frac (81364625641005317149439324891031263640186831244115642700730373355071182477759118891524451446148723402169614580264924745418596) (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755) := rfl
  have hBridge8 : q11EdgeS001G019082P00LogP6 = N3.frac (846830461756693525536944254775637023426607401288932065972238979617057896173255239201596202893417715037833638237593590299165941511466561) (32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1274892828593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274892828592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2374404456369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374404456368 rfl
  have hInt15 : (0 : Int) * 2374404456369 ≤ (175381200817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175381200817 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G019082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175381200817 : Int) * (81364625641005317149439324891031263640186831244115642700730373355071182477759118891524451446148723402169614580264924745418596 : Int) * (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 : Int) = (14269825748945180876750592237670860690704877081823135482067813841957125099461523666467428258342775320244096628196933931837651385802192932 : Int) * 2374404456369 * 81216440638722210774373011805321419258251428598897018907535948941222535265436743904486013925305201906072521193564724854024755 := rfl
  have hBridge21 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0) = N3.frac (14269825748945180876750592237670860690704877081823135482067813841957125099461523666467428258342775320244096628196933931837651385802192932) (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14269825748945180876750592237670860690704877081823135482067813841957125099461523666467428258342775320244096628196933931837651385802192932 : Int) * (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 : Int) = (28539651497890361753501184475341721381409754163646270964135627683914250198923047332934856516685550640488193256393867863675302771604385864 : Int) * 1 * 192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) = N3.frac (28539651497890361753501184475341721381409754163646270964135627683914250198923047332934856516685550640488193256393867863675302771604385864) (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76244949848386746187623851630340822331902821387625021103678151074879325727050379533884562281986293791035184228143046869490259557939435482474898124530300407642609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175381200817 : Int) * (846830461756693525536944254775637023426607401288932065972238979617057896173255239201596202893417715037833638237593590299165941511466561 : Int) * (76244949848386746187623851630340822331902821387625021103678151074879325727050379533884562281986293791035184228143046869490259557939435482474898124530300407642609 : Int) = (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337 : Int) * 2374404456369 * 32111188826263606671201673641345038293781951299210112783864157075029281265114242502523928382719883262302784064667927640390089572269355794330393488961 := rfl
  have hBridge31 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) = N3.frac (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337) (76244949848386746187623851630340822331902821387625021103678151074879325727050379533884562281986293791035184228143046869490259557939435482474898124530300407642609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2374404456369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (175381200817 : Int) * (175381200817 : Int) * (5637796522424966424664161 : Int) = (30758565600012881467489 : Int) * 2374404456369 * 2374404456369 := rfl
  have hBridge36 : (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) = N3.frac (30758565600012881467489) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G019082P00LogY ^ 2) = (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogY) := pow_two q11EdgeS001G019082P00LogY
  have hBridge38 : (q11EdgeS001G019082P00LogY ^ 2) = N3.frac (30758565600012881467489) (5637796522424966424664161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5637796522424966424664161 - (30758565600012881467489 : Int) * 1) * (5637796522424966424664161 : Int) = (5607037956824953543196672 : Int) * 1 * 5637796522424966424664161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2)) = N3.frac (5607037956824953543196672) (5637796522424966424664161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76244949848386746187623851630340822331902821387625021103678151074879325727050379533884562281986293791035184228143046869490259557939435482474898124530300407642609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5637796522424966424664161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75828974336987379598742548295662199967504358540810544141625205005836629936363122227050678848433406467465078302245141952292417139286225307565792433698841053626368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5607037956824953543196672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337 : Int) * 5637796522424966424664161 * (75828974336987379598742548295662199967504358540810544141625205005836629936363122227050678848433406467465078302245141952292417139286225307565792433698841053626368 : Int) = (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337 : Int) * 76244949848386746187623851630340822331902821387625021103678151074879325727050379533884562281986293791035184228143046869490259557939435482474898124530300407642609 * (5607037956824953543196672 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))) = N3.frac (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337) (75828974336987379598742548295662199967504358540810544141625205005836629936363122227050678848433406467465078302245141952292417139286225307565792433698841053626368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75828974336987379598742548295662199967504358540810544141625205005836629936363122227050678848433406467465078302245141952292417139286225307565792433698841053626368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337 : Int) * (37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184 : Int) = (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337 : Int) * 1 * 75828974336987379598742548295662199967504358540810544141625205005836629936363122227050678848433406467465078302245141952292417139286225307565792433698841053626368 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2)))) = N3.frac (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337) (37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G019082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G019082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G019082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G019082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637446414297 : Int) * 1099511627776 - (1274892828593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G019082P00LogUp - q11EdgeS001G019082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274892828593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1274892828593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1274892828593 : Int) = (1 : Int) * 1099511627776 * (1274892828593 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G019082P00LogUp - q11EdgeS001G019082P00LogDown) / q11EdgeS001G019082P00LogDown) = N3.frac (1) (1274892828593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28539651497890361753501184475341721381409754163646270964135627683914250198923047332934856516685550640488193256393867863675302771604385864 : Int) * 37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184 - (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337 : Int) * 192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595) * (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) = (2160309274513512705708509248409145133612632064052539746073311691331158786303325736159730779999946966410089689500753059307441967440216559679615479771353543305272463 : Int) * 192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 * 37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) = N3.frac (2160309274513512705708509248409145133612632064052539746073311691331158786303325736159730779999946966410089689500753059307441967440216559679615479771353543305272463) (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G019082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2160309274513512705708509248409145133612632064052539746073311691331158786303325736159730779999946966410089689500753059307441967440216559679615479771353543305272463 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840) * (1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 : Int) = (2135863836726292047044334401337988963004325978970288834690254355348627182791376352641344663004771711793870123288457300140301837173523671323469076698243291041899123887787168891231 : Int) * 14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) + ((q11EdgeS001G019082P00LogK : Rat) * L2.lo)) = N3.frac (2135863836726292047044334401337988963004325978970288834690254355348627182791376352641344663004771711793870123288457300140301837173523671323469076698243291041899123887787168891231) (1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28539651497890361753501184475341721381409754163646270964135627683914250198923047332934856516685550640488193256393867863675302771604385864 : Int) * 37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184 + (148518143271303505796118538099340408084681966106472699301747936831334400647477212931012514406595168728515582060385131419090045095829393442921380337 : Int) * 192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595) * (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) = (2160309274513627064678828152108608144886968556166764951187213675309621132214685863648229337453903846046182767780674016305628463991409259014339268404304592768131953 : Int) * 192840678583010370004530985612439423755200010539881695532162609123108034981181263025888588354678061704195907284495281538235711277443414595 * 37914487168493689799371274147831099983752179270405272070812602502918314968181561113525339424216703233732539151122570976146208569643112653782896216849420526813184 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) = N3.frac (2160309274513627064678828152108608144886968556166764951187213675309621132214685863648229337453903846046182767780674016305628463991409259014339268404304592768131953) (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274892828593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2160309274513627064678828152108608144886968556166764951187213675309621132214685863648229337453903846046182767780674016305628463991409259014339268404304592768131953 : Int) * 1274892828593 + (1 : Int) * 14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840) * (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) = (2160309274525076715372980796373954519945221353149477823118404190009157018808283337798226358895896789756759210936110134879517383469666894211190356737490917400830833 : Int) * 14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 * 1274892828593 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) + ((q11EdgeS001G019082P00LogUp - q11EdgeS001G019082P00LogDown) / q11EdgeS001G019082P00LogDown)) = N3.frac (2160309274525076715372980796373954519945221353149477823118404190009157018808283337798226358895896789756759210936110134879517383469666894211190356737490917400830833) (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G019082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2160309274525076715372980796373954519945221353149477823118404190009157018808283337798226358895896789756759210936110134879517383469666894211190356737490917400830833 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840) * (1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 : Int) = (2135863836727394876948286590123975818270716318839861285712648695550597311041449147132706536767040696150186120678441806467172705014845112419127136539853491050193343866784786022049 : Int) * 14597077559870070572757940546914973493744589019106029747262851963623551262749901028707255678323430744987027573182189825816290299312598371706415043487026902823075840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) + ((q11EdgeS001G019082P00LogUp - q11EdgeS001G019082P00LogDown) / q11EdgeS001G019082P00LogDown)) + ((q11EdgeS001G019082P00LogK : Rat) * L2.hi)) = N3.frac (2135863836727394876948286590123975818270716318839861285712648695550597311041449147132706536767040696150186120678441806467172705014845112419127136539853491050193343866784786022049) (1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686970106292 : Int) * 1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 ≤ (2135863836726292047044334401337988963004325978970288834690254355348627182791376352641344663004771711793870123288457300140301837173523671323469076698243291041899123887787168891231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1117209342193997106190654949388150057919852930109092117048386586846579060138239317755060228101160302751424844761726602247532627701906660592440254141130583321155634244025902432256 rfl
  have hInt114 : (2135863836726292047044334401337988963004325978970288834690254355348627182791376352641344663004771711793870123288457300140301837173523671323469076698243291041899123887787168891231 : Int) * 1099511627776 < ((1686970106292 : Int)+1) * 1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274876454149813029913732386094921602479067989223987196922451193497769014083362266556163343516293343430351924226137875464744813257317885049116966650402591462844365755974097567743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) + ((q11EdgeS001G019082P00LogK : Rat) * L2.lo))) = N3.frac (1686970106292) 1099511627776 := root129_rdn_cert (1686970106292 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686970106294 : Int)-1) * 1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 < (2135863836727394876948286590123975818270716318839861285712648695550597311041449147132706536767040696150186120678441806467172705014845112419127136539853491050193343866784786022049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937697848704707797844728146393239091316409167574849227515241120867251647607057524861632897254988533460480106651420753300364160679776417293730781354103918777046178574947816833023 rfl
  have hInt118 : (2135863836727394876948286590123975818270716318839861285712648695550597311041449147132706536767040696150186120678441806467172705014845112419127136539853491050193343866784786022049 : Int) * 1099511627776 ≤ (1686970106294 : Int) * 1392085796343810136104387335483071660398920919333079313970837780344348074221601584311223571617453646181776768987864477712277440959224545641557220791533174784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454387947639102338259659189089832569082511751758230086455596659477096426614544059449590674362465112721296662336443724411913280279448128347826439437429256006953821425052183166976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) + ((q11EdgeS001G019082P00LogUp - q11EdgeS001G019082P00LogDown) / q11EdgeS001G019082P00LogDown)) + ((q11EdgeS001G019082P00LogK : Rat) * L2.hi))) = N3.frac (1686970106294) 1099511627776 := root129_rup_cert (1686970106294 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G019082P00LogPositive.lo = N3.frac (421742526573) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G019082P00LogPositive.hi = N3.frac (843485053147) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686970106292 : Int) * 274877906944 = (421742526573 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) + ((q11EdgeS001G019082P00LogK : Rat) * L2.lo))) = q11EdgeS001G019082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686970106294 : Int) * 549755813888 = (843485053147 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082P00LogY * q11EdgeS001G019082P00LogP6) / ((1 : Rat) - (q11EdgeS001G019082P00LogY ^ 2))))) + ((q11EdgeS001G019082P00LogUp - q11EdgeS001G019082P00LogDown) / q11EdgeS001G019082P00LogDown)) + ((q11EdgeS001G019082P00LogK : Rat) * L2.hi))) = q11EdgeS001G019082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G019082P00LogValue : QI := ⟨((421742526573 : Rat) / 274877906944), ((843485053147 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P00LogValue_exact : logI q11EdgeS001G019082P00LogArgument = q11EdgeS001G019082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P00LogArgument q11EdgeS001G019082P00LogK q11EdgeS001G019082P00LogPositive q11EdgeS001G019082P00LogValue q11EdgeS001G019082P00LogK_exact q11EdgeS001G019082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P00LogArgument = N3.frac (454824102202024164932353888256223273990961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (454824102202024164932353888256223273990961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454824102202024164932353888256223273990960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P00LogPositive.lo = N3.frac (421742526573) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G019082P00LogPositive.hi = N3.frac (843485053147) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G019082P00LogValue.lo = N3.frac (421742526573) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G019082P00LogValue.hi = N3.frac (843485053147) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (421742526573 : Int) * 274877906944 = (421742526573 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G019082P00LogPositive.lo = q11EdgeS001G019082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (843485053147 : Int) * 549755813888 = (843485053147 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G019082P00LogPositive.hi = q11EdgeS001G019082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P00AtanMagnitude : Rat := ((673614178031960323719 : Rat) / 32680902012500000000)
def q11EdgeS001G019082P00AtanReduced : Rat := ((32680902012500000000 : Rat) / 673614178031960323719)
def q11EdgeS001G019082P00AtanRatio : Rat := ((32680902012500000000 : Rat) / 673614178031960323719)
def q11EdgeS001G019082P00AtanDown : Rat := ((26671819671 : Rat) / 549755813888)
def q11EdgeS001G019082P00AtanUp : Rat := ((53343639343 : Rat) / 1099511627776)
def q11EdgeS001G019082P00AtanIndex : Nat := 0
theorem q11EdgeS001G019082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P00AtanArgument = q11EdgeS001G019082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P00AtanArgument = N3.frac (673614178031960323719) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (673614178031960323719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673614178031960323719 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P00AtanMagnitude = N3.frac (673614178031960323719) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673614178031960323719 : Int) * 32680902012500000000 = (673614178031960323719 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082P00AtanArgument = q11EdgeS001G019082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P00AtanMagnitude = q11EdgeS001G019082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P00AtanMagnitude = N3.frac (673614178031960323719) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (673614178031960323719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640933276019460323718 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (673614178031960323719 : Int) = (32680902012500000000 : Int) * 1 * (673614178031960323719 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P00AtanMagnitude) = N3.frac (32680902012500000000) (673614178031960323719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P00AtanReduced = N3.frac (32680902012500000000) (673614178031960323719) := rfl
  have hInt14 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 673614178031960323719 = (32680902012500000000 : Int) * 673614178031960323719 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P00AtanMagnitude) = q11EdgeS001G019082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P00AtanIndex_exact : atIdx q11EdgeS001G019082P00AtanReduced = q11EdgeS001G019082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P00AtanReduced = N3.frac (32680902012500000000) (673614178031960323719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673614178031960323719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673614178031960323718 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 673614178031960323719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412166961931960323718 rfl
  have hBridge13 : q11EdgeS001G019082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P00AtanIndex]
theorem q11EdgeS001G019082P00AtanRatio_exact : (q11EdgeS001G019082P00AtanReduced - (q11EdgeS001G019082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P00AtanReduced * ((q11EdgeS001G019082P00AtanIndex : Rat) / 4)) = q11EdgeS001G019082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P00AtanReduced = N3.frac (32680902012500000000) (673614178031960323719) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 673614178031960323719) * (673614178031960323719 : Int) = (32680902012500000000 : Int) * 673614178031960323719 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P00AtanReduced - ((q11EdgeS001G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (673614178031960323719) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673614178031960323719 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P00AtanReduced * ((q11EdgeS001G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P00AtanReduced * ((q11EdgeS001G019082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (673614178031960323719 : Int) = (32680902012500000000 : Int) * 673614178031960323719 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P00AtanReduced - ((q11EdgeS001G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P00AtanReduced * ((q11EdgeS001G019082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (673614178031960323719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P00AtanRatio = N3.frac (32680902012500000000) (673614178031960323719) := rfl
  have hInt35 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673614178031960323719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 673614178031960323719 = (32680902012500000000 : Int) * 673614178031960323719 := rfl
  have hBridge38 : ((q11EdgeS001G019082P00AtanReduced - ((q11EdgeS001G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P00AtanReduced * ((q11EdgeS001G019082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P00AtanDown_exact : rdn q11EdgeS001G019082P00AtanRatio = q11EdgeS001G019082P00AtanDown := by
  have hBridge1 : q11EdgeS001G019082P00AtanRatio = N3.frac (32680902012500000000) (673614178031960323719) := rfl
  have hInt2 : 0 < (673614178031960323719 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53343639342 : Int) * 673614178031960323719 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357158441480095847102 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((53343639342 : Int)+1) * 673614178031960323719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316455736551864476616 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P00AtanRatio) = N3.frac (53343639342) 1099511627776 := root129_rdn_cert (53343639342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53343639342 : Int) * 549755813888 = (26671819671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P00AtanRatio) = q11EdgeS001G019082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P00AtanUp_exact : rup q11EdgeS001G019082P00AtanRatio = q11EdgeS001G019082P00AtanUp := by
  have hBridge1 : q11EdgeS001G019082P00AtanRatio = N3.frac (32680902012500000000) (673614178031960323719) := rfl
  have hInt2 : 0 < (673614178031960323719 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53343639343 : Int)-1) * 673614178031960323719 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357158441480095847101 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (53343639343 : Int) * 673614178031960323719 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316455736551864476617 rfl
  have hBridge5 : (rup q11EdgeS001G019082P00AtanRatio) = N3.frac (53343639343) 1099511627776 := root129_rup_cert (53343639343 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P00AtanUp = N3.frac (53343639343) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53343639343 : Int) * 1099511627776 = (53343639343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P00AtanRatio) = q11EdgeS001G019082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P00AtanH0 : Rat := ((138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339 : Rat) / (55 * 2 ^ 390))
def q11EdgeS001G019082P00AtanH1 : Rat := ((458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423 : Rat) / (165 * 2 ^ 312))
def q11EdgeS001G019082P00AtanH2 : Rat := ((303167209240901192210114175448159266091120488924761219302850212007240459 : Rat) / (55 * 2 ^ 234))
def q11EdgeS001G019082P00AtanH3 : Rat := ((1002946446203794866430086696016209513112238731751 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G019082P00AtanH4 : Rat := ((3318143530259169147507815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G019082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P00AtanP1 : Rat := ((711385964562342548241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G019082P00AtanP2 : Rat := ((506069990576294487873509720210181412194081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G019082P00AtanP3 : Rat := ((360011088382172857892755320813121715871844020725195500397161521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G019082P00AtanP4 : Rat := ((256106835361890791762519707496729452293588188994696321736782785966538181282411434561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G019082P00AtanP5 : Rat := ((182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G019082P00AtanP6 : Rat := ((129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G019082P00AtanH6_exact : hsum (-q11EdgeS001G019082P00AtanDown ^ 2) 6 0 = q11EdgeS001G019082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge8 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (-711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P00AtanH5_exact : hsum (-q11EdgeS001G019082P00AtanDown ^ 2) 5 1 = q11EdgeS001G019082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge8 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (-711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-711385964562342548241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH6)) = q11EdgeS001G019082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P00AtanDown ^ 2) 5 0 q11EdgeS001G019082P00AtanH6 q11EdgeS001G019082P00AtanH5 q11EdgeS001G019082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2608930e92c262b0 : q11EdgeS001G019082P00AtanH4 = N3.frac (3318143530259169147507815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanH4_exact : hsum (-q11EdgeS001G019082P00AtanDown ^ 2) 4 2 = q11EdgeS001G019082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge8 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (-711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P00AtanH4 = N3.frac (3318143530259169147507815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2608930e92c262b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-711385964562342548241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-711385964562342548241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH5) = N3.frac (-711385964562342548241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-711385964562342548241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318143530259169147507815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH5)) = N3.frac (3318143530259169147507815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318143530259169147507815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318143530259169147507815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH5)) = q11EdgeS001G019082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P00AtanDown ^ 2) 4 1 q11EdgeS001G019082P00AtanH5 q11EdgeS001G019082P00AtanH4 q11EdgeS001G019082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75607e1444b629f2 : q11EdgeS001G019082P00AtanH3 = N3.frac (1002946446203794866430086696016209513112238731751) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanH3_exact : hsum (-q11EdgeS001G019082P00AtanDown ^ 2) 3 3 = q11EdgeS001G019082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge8 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (-711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P00AtanH3 = N3.frac (1002946446203794866430086696016209513112238731751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_75607e1444b629f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P00AtanH4 = N3.frac (3318143530259169147507815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2608930e92c262b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-711385964562342548241 : Int) * (3318143530259169147507815 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-262275637314412833563803782319294700173555935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH4) = N3.frac (-262275637314412833563803782319294700173555935) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-262275637314412833563803782319294700173555935 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002946446203794866430086696016209513112238731751 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH4)) = N3.frac (1002946446203794866430086696016209513112238731751) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002946446203794866430086696016209513112238731751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002946446203794866430086696016209513112238731751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH4)) = q11EdgeS001G019082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P00AtanDown ^ 2) 3 2 q11EdgeS001G019082P00AtanH4 q11EdgeS001G019082P00AtanH3 q11EdgeS001G019082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6526b80b01db3ab3 : q11EdgeS001G019082P00AtanH2 = N3.frac (303167209240901192210114175448159266091120488924761219302850212007240459) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanH2_exact : hsum (-q11EdgeS001G019082P00AtanDown ^ 2) 2 4 = q11EdgeS001G019082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge8 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (-711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P00AtanH2 = N3.frac (303167209240901192210114175448159266091120488924761219302850212007240459) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6526b80b01db3ab3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P00AtanH3 = N3.frac (1002946446203794866430086696016209513112238731751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_75607e1444b629f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-711385964562342548241 : Int) * (1002946446203794866430086696016209513112238731751 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-101926003576722887403016498405970763345661170147157824860170767985713 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH3) = N3.frac (-101926003576722887403016498405970763345661170147157824860170767985713) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-101926003576722887403016498405970763345661170147157824860170767985713 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303167209240901192210114175448159266091120488924761219302850212007240459 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH3)) = N3.frac (303167209240901192210114175448159266091120488924761219302850212007240459) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303167209240901192210114175448159266091120488924761219302850212007240459 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303167209240901192210114175448159266091120488924761219302850212007240459 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH3)) = q11EdgeS001G019082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P00AtanDown ^ 2) 2 3 q11EdgeS001G019082P00AtanH3 q11EdgeS001G019082P00AtanH2 q11EdgeS001G019082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c33d5e72af2ab980 : q11EdgeS001G019082P00AtanH1 = N3.frac (458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanH1_exact : hsum (-q11EdgeS001G019082P00AtanDown ^ 2) 1 5 = q11EdgeS001G019082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge8 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (-711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P00AtanH1 = N3.frac (458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c33d5e72af2ab980
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P00AtanH2 = N3.frac (303167209240901192210114175448159266091120488924761219302850212007240459) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6526b80b01db3ab3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-711385964562342548241 : Int) * (303167209240901192210114175448159266091120488924761219302850212007240459 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-215668897569512023836782182921984455648838700740389662508489548201594154639996171256494482619 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH2) = N3.frac (-215668897569512023836782182921984455648838700740389662508489548201594154639996171256494482619) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-215668897569512023836782182921984455648838700740389662508489548201594154639996171256494482619 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH2)) = N3.frac (458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH2)) = q11EdgeS001G019082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P00AtanDown ^ 2) 1 4 q11EdgeS001G019082P00AtanH2 q11EdgeS001G019082P00AtanH1 q11EdgeS001G019082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_191826a9c091c2af : q11EdgeS001G019082P00AtanH0 = N3.frac (138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanH0_exact : hsum (-q11EdgeS001G019082P00AtanDown ^ 2) 0 6 = q11EdgeS001G019082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge8 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (-711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P00AtanH0 = N3.frac (138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_191826a9c091c2af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P00AtanH1 = N3.frac (458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c33d5e72af2ab980
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-711385964562342548241 : Int) * (458256458055924489443045098136098758754728283622840949555784251785950236746764504655226277417423 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-108665737477012171068237323504500700672157838343890377412813839552603594651551367479644474119490981077383347423800981 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH1) = N3.frac (-108665737477012171068237323504500700672157838343890377412813839552603594651551367479644474119490981077383347423800981) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-108665737477012171068237323504500700672157838343890377412813839552603594651551367479644474119490981077383347423800981 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH1)) = N3.frac (138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P00AtanDown ^ 2)) * q11EdgeS001G019082P00AtanH1)) = q11EdgeS001G019082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P00AtanDown ^ 2) 0 5 q11EdgeS001G019082P00AtanH1 q11EdgeS001G019082P00AtanH0 q11EdgeS001G019082P00AtanH1_exact hBridge33
theorem q11EdgeS001G019082P00AtanP0_exact : (q11EdgeS001G019082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2ae80c3c7a9206ce : q11EdgeS001G019082P00AtanP1 = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanP1_exact : (q11EdgeS001G019082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P00AtanP1 = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ae80c3c7a9206ce
  have hBridge2 : q11EdgeS001G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge10 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (711385964562342548241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P00AtanP0 * (q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (711385964562342548241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (711385964562342548241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P00AtanP0 * (q11EdgeS001G019082P00AtanDown ^ 2)) = q11EdgeS001G019082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00AtanDown ^ 2) 0 q11EdgeS001G019082P00AtanP0 q11EdgeS001G019082P00AtanP1 q11EdgeS001G019082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0b130414a5fee68 : q11EdgeS001G019082P00AtanP2 = N3.frac (506069990576294487873509720210181412194081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanP2_exact : (q11EdgeS001G019082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P00AtanP2 = N3.frac (506069990576294487873509720210181412194081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0b130414a5fee68
  have hBridge2 : q11EdgeS001G019082P00AtanP1 = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ae80c3c7a9206ce
  have hBridge3 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge10 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (711385964562342548241 : Int) * (711385964562342548241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (506069990576294487873509720210181412194081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P00AtanP1 * (q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (506069990576294487873509720210181412194081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506069990576294487873509720210181412194081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (506069990576294487873509720210181412194081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P00AtanP1 * (q11EdgeS001G019082P00AtanDown ^ 2)) = q11EdgeS001G019082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00AtanDown ^ 2) 1 q11EdgeS001G019082P00AtanP1 q11EdgeS001G019082P00AtanP2 q11EdgeS001G019082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_992e0e57be1737ab : q11EdgeS001G019082P00AtanP3 = N3.frac (360011088382172857892755320813121715871844020725195500397161521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanP3_exact : (q11EdgeS001G019082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P00AtanP3 = N3.frac (360011088382172857892755320813121715871844020725195500397161521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_992e0e57be1737ab
  have hBridge2 : q11EdgeS001G019082P00AtanP2 = N3.frac (506069990576294487873509720210181412194081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0b130414a5fee68
  have hBridge3 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge10 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (506069990576294487873509720210181412194081 : Int) * (711385964562342548241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (360011088382172857892755320813121715871844020725195500397161521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P00AtanP2 * (q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (360011088382172857892755320813121715871844020725195500397161521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (360011088382172857892755320813121715871844020725195500397161521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (360011088382172857892755320813121715871844020725195500397161521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P00AtanP2 * (q11EdgeS001G019082P00AtanDown ^ 2)) = q11EdgeS001G019082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00AtanDown ^ 2) 2 q11EdgeS001G019082P00AtanP2 q11EdgeS001G019082P00AtanP3 q11EdgeS001G019082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f3402845ed39e2b5 : q11EdgeS001G019082P00AtanP4 = N3.frac (256106835361890791762519707496729452293588188994696321736782785966538181282411434561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanP4_exact : (q11EdgeS001G019082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P00AtanP4 = N3.frac (256106835361890791762519707496729452293588188994696321736782785966538181282411434561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3402845ed39e2b5
  have hBridge2 : q11EdgeS001G019082P00AtanP3 = N3.frac (360011088382172857892755320813121715871844020725195500397161521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_992e0e57be1737ab
  have hBridge3 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge10 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (360011088382172857892755320813121715871844020725195500397161521 : Int) * (711385964562342548241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (256106835361890791762519707496729452293588188994696321736782785966538181282411434561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P00AtanP3 * (q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (256106835361890791762519707496729452293588188994696321736782785966538181282411434561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256106835361890791762519707496729452293588188994696321736782785966538181282411434561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (256106835361890791762519707496729452293588188994696321736782785966538181282411434561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P00AtanP3 * (q11EdgeS001G019082P00AtanDown ^ 2)) = q11EdgeS001G019082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00AtanDown ^ 2) 3 q11EdgeS001G019082P00AtanP3 q11EdgeS001G019082P00AtanP4 q11EdgeS001G019082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c7780302fbf1fe0d : q11EdgeS001G019082P00AtanP5 = N3.frac (182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanP5_exact : (q11EdgeS001G019082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P00AtanP5 = N3.frac (182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c7780302fbf1fe0d
  have hBridge2 : q11EdgeS001G019082P00AtanP4 = N3.frac (256106835361890791762519707496729452293588188994696321736782785966538181282411434561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3402845ed39e2b5
  have hBridge3 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge10 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256106835361890791762519707496729452293588188994696321736782785966538181282411434561 : Int) * (711385964562342548241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P00AtanP4 * (q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P00AtanP4 * (q11EdgeS001G019082P00AtanDown ^ 2)) = q11EdgeS001G019082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00AtanDown ^ 2) 4 q11EdgeS001G019082P00AtanP4 q11EdgeS001G019082P00AtanP5 q11EdgeS001G019082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6ada73757790d4e : q11EdgeS001G019082P00AtanP6 = N3.frac (129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanP6_exact : (q11EdgeS001G019082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P00AtanP6 = N3.frac (129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f6ada73757790d4e
  have hBridge2 : q11EdgeS001G019082P00AtanP5 = N3.frac (182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c7780302fbf1fe0d
  have hBridge3 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26671819671 : Int) * (26671819671 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (711385964562342548241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P00AtanDown ^ 2) = (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanDown) := pow_two q11EdgeS001G019082P00AtanDown
  have hBridge10 : (q11EdgeS001G019082P00AtanDown ^ 2) = N3.frac (711385964562342548241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182190808104927740180047258446247332295759036223138857990713218052823466555921389639372757188429157157201 : Int) * (711385964562342548241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P00AtanP5 * (q11EdgeS001G019082P00AtanDown ^ 2)) = N3.frac (129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P00AtanP5 * (q11EdgeS001G019082P00AtanDown ^ 2)) = q11EdgeS001G019082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P00AtanDown ^ 2) 5 q11EdgeS001G019082P00AtanP5 q11EdgeS001G019082P00AtanP6 q11EdgeS001G019082P00AtanP5_exact hBridge19
def q11EdgeS001G019082P00AtanSeries : QI := ⟨((14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Rat) / (715 * 2 ^ 507)), ((14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G019082P00AtanShifted : QI := ⟨((14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Rat) / (715 * 2 ^ 507)), ((14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS001G019082P00AtanPositive : QI := ⟨((8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067 : Rat) / (13637542724609375 * 2 ^ 507)), ((8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS001G019082P00AtanValue : QI := ⟨((418451745217 : Rat) / 274877906944), ((836903490435 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e423a711c709bed3 : q11EdgeS001G019082P00AtanSeries.lo = N3.frac (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68f2e0949530e722 : q11EdgeS001G019082P00AtanSeries.hi = N3.frac (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanSeries_exact : atser q11EdgeS001G019082P00AtanRatio = q11EdgeS001G019082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P00AtanRatio q11EdgeS001G019082P00AtanDown q11EdgeS001G019082P00AtanUp q11EdgeS001G019082P00AtanH0 q11EdgeS001G019082P00AtanP6 q11EdgeS001G019082P00AtanSeries
    q11EdgeS001G019082P00AtanDown_exact q11EdgeS001G019082P00AtanUp_exact q11EdgeS001G019082P00AtanH0_exact q11EdgeS001G019082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P00AtanDown = N3.frac (26671819671) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G019082P00AtanUp = N3.frac (53343639343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P00AtanH0 = N3.frac (138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_191826a9c091c2af
  have hBridge7 : q11EdgeS001G019082P00AtanP6 = N3.frac (129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f6ada73757790d4e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (26671819671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26671819671 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (26671819671 : Int) * (138586396073831554656153983829001019893208524393694481893765178943392337041018629984698572743075412074561947178456191339 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (3696351364935017627818519467095365302666741440228623830538279431997206730561302629103353821494383204806732261462410791567280029469 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanH0) = N3.frac (3696351364935017627818519467095365302666741440228623830538279431997206730561302629103353821494383204806732261462410791567280029469) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26671819671 : Int) * (129607983758116676894136554037358140126115510262253988704604755362134320830572130004804875405311337912198335762448273763033441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3456880770718384888698182526533763310687702087430988304729688922347916906873078795246524000352087040405899642642330651272868524294617911 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanP6) = N3.frac (3456880770718384888698182526533763310687702087430988304729688922347916906873078795246524000352087040405899642642330651272868524294617911) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3456880770718384888698182526533763310687702087430988304729688922347916906873078795246524000352087040405899642642330651272868524294617911 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3456880770718384888698182526533763310687702087430988304729688922347916906873078795246524000352087040405899642642330651272868524294617911 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanP6) / (13 : Rat)) = N3.frac (3456880770718384888698182526533763310687702087430988304729688922347916906873078795246524000352087040405899642642330651272868524294617911) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3696351364935017627818519467095365302666741440228623830538279431997206730561302629103353821494383204806732261462410791567280029469 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3456880770718384888698182526533763310687702087430988304729688922347916906873078795246524000352087040405899642642330651272868524294617911 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanH0) - ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanP6) / (13 : Rat))) = N3.frac (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3696351364935017627818519467095365302666741440228623830538279431997206730561302629103353821494383204806732261462410791567280029469 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3456880770718384888698182526533763310687702087430988304729688922347916906873078795246524000352087040405899642642330651272868524294617911 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (14522997461172588423246435564093852953194277033154306999576590774632988911292785006238340671698897840183706605983550069034721080425218842894907515966961873 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanH0) + ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanP6) / (13 : Rat))) = N3.frac (14522997461172588423246435564093852953194277033154306999576590774632988911292785006238340671698897840183706605983550069034721080425218842894907515966961873) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53343639343 : Int) * 549755813888 - (26671819671 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G019082P00AtanUp - q11EdgeS001G019082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((14522997461172588423246435564093852953194277033154306999576590774632988911292785006238340671698897840183706605983550069034721080425218842894907515966961873 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanH0) + ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P00AtanUp - q11EdgeS001G019082P00AtanDown)) = N3.frac (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P00AtanSeries.lo = N3.frac (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e423a711c709bed3
  have hBridge52 : q11EdgeS001G019082P00AtanSeries.hi = N3.frac (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68f2e0949530e722
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanH0) - ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanP6) / (13 : Rat))) = q11EdgeS001G019082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanH0) + ((q11EdgeS001G019082P00AtanDown * q11EdgeS001G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P00AtanUp - q11EdgeS001G019082P00AtanDown)) = q11EdgeS001G019082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5704dfb178805917 : q11EdgeS001G019082P00AtanShifted.lo = N3.frac (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b1adacd9022351d : q11EdgeS001G019082P00AtanShifted.hi = N3.frac (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanShifted_exact : atanS q11EdgeS001G019082P00AtanReduced = q11EdgeS001G019082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P00AtanReduced q11EdgeS001G019082P00AtanRatio q11EdgeS001G019082P00AtanIndex q11EdgeS001G019082P00AtanSeries q11EdgeS001G019082P00AtanShifted
    q11EdgeS001G019082P00AtanIndex_exact q11EdgeS001G019082P00AtanRatio_exact q11EdgeS001G019082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P00AtanSeries.lo = N3.frac (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e423a711c709bed3
  have hBridge5 : q11EdgeS001G019082P00AtanSeries.hi = N3.frac (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68f2e0949530e722
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P00AtanSeries.lo) = N3.frac (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P00AtanSeries.hi) = N3.frac (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P00AtanShifted.lo = N3.frac (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5704dfb178805917
  have hBridge17 : q11EdgeS001G019082P00AtanShifted.hi = N3.frac (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b1adacd9022351d
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P00AtanSeries.lo) = q11EdgeS001G019082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P00AtanSeries.hi) = q11EdgeS001G019082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_001f5b111c9521d5 : q11EdgeS001G019082P00AtanPositive.lo = N3.frac (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0549d740dc5aa55 : q11EdgeS001G019082P00AtanPositive.hi = N3.frac (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P00AtanPositive_exact : atanP q11EdgeS001G019082P00AtanMagnitude = q11EdgeS001G019082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P00AtanMagnitude q11EdgeS001G019082P00AtanReduced q11EdgeS001G019082P00AtanShifted q11EdgeS001G019082P00AtanPositive
    q11EdgeS001G019082P00AtanReduced_exact q11EdgeS001G019082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P00AtanMagnitude = N3.frac (673614178031960323719) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (673614178031960323719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640933276019460323718 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P00AtanShifted.lo = N3.frac (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5704dfb178805917
  have hBridge24 : q11EdgeS001G019082P00AtanShifted.hi = N3.frac (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b1adacd9022351d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (14522997461445055490321134593077964527816117109888956373600694091633025193779618599165114648552659908505288241649965627598173928981156990186251647313885393 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P00AtanShifted.hi) = N3.frac (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (14522997461172588042989550785071515196394199114440342823929361157224275391027003547967480915660230363066066567253975624385760389768847202879369843558991663 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P00AtanShifted.lo) = N3.frac (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P00AtanPositive.lo = N3.frac (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_001f5b111c9521d5
  have hBridge46 : q11EdgeS001G019082P00AtanPositive.hi = N3.frac (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0549d740dc5aa55
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P00AtanShifted.hi) = q11EdgeS001G019082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P00AtanShifted.lo) = q11EdgeS001G019082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P00AtanValue_exact : atanI q11EdgeS001G019082P00AtanArgument = q11EdgeS001G019082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P00AtanArgument q11EdgeS001G019082P00AtanMagnitude q11EdgeS001G019082P00AtanPositive q11EdgeS001G019082P00AtanValue
    q11EdgeS001G019082P00AtanMagnitude_exact q11EdgeS001G019082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P00AtanArgument = N3.frac (673614178031960323719) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (673614178031960323719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673614178031960323719 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P00AtanPositive.lo = N3.frac (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_001f5b111c9521d5
  have hBridge10 : q11EdgeS001G019082P00AtanPositive.hi = N3.frac (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0549d740dc5aa55
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1673806980868 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1319961933871338024954475808189461696754008367906718587660517768909926841288455830505180687413301577189856417123001639655800074495705157489557962431001678447639099604992 rfl
  have hInt13 : (8698602274443126125782306115378666910933618280292650780620126164260158650882146364118670929862442693458167538734709762787109992091661541572255626361136163603967544694067 : Int) * 1099511627776 < ((1673806980868 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4394086612627054155366399761223949909288225672427244606872083129988353589447243160563027603634114126821090797601621042892027900187664119935075575719398321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P00AtanPositive.lo) = N3.frac (1673806980868) 1099511627776 := root129_rdn_cert (1673806980868 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1673806980870 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1319969939849516398674682577434609827218737719001043387195467086823232798278002228692890551648264917874717518143681663897127456892223982233456742936540431907781601132543 rfl
  have hInt17 : (8698602274448323029942414440386672508069924157991871875165980128773518793597985162283771495927796251459758383244679927000760872635734289294894702982197314838807997541069 : Int) * 1099511627776 ≤ (1673806980870 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4394078606648875781646192991978801778823496321332919807337133812075047632457696762375317739399150786136229696580941018650700517791145295191176795213859568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS001G019082P00AtanPositive.hi) = N3.frac (1673806980870) 1099511627776 := root129_rup_cert (1673806980870 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P00AtanValue.lo = N3.frac (418451745217) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G019082P00AtanValue.hi = N3.frac (836903490435) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673806980868 : Int) * 274877906944 = (418451745217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P00AtanPositive.lo) = q11EdgeS001G019082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673806980870 : Int) * 549755813888 = (836903490435 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P00AtanPositive.hi) = q11EdgeS001G019082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P00 : EV := ⟨⟨((-376052877145 : Rat) / 1099511627776), ((-188026438571 : Rat) / 549755813888)⟩, ⟨((421742526573 : Rat) / 549755813888), ((843485053147 : Rat) / 1099511627776)⟩, ⟨((418451745217 : Rat) / 274877906944), ((836903490435 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G019082P00AtU_exact : edge q11EdgeS001G019082P00U q11EdgeS001G019082Y = q11EdgeS001G019082P00 := by
  refine q11Edge082_exact q11EdgeS001G019082P00U q11EdgeS001G019082Y q11EdgeS001G019082P00LogArgument q11EdgeS001G019082P00AtanArgument q11EdgeS001G019082P00LogValue q11EdgeS001G019082P00AtanValue q11EdgeS001G019082P00
    q11EdgeS001G019082P00LogArgument_exact q11EdgeS001G019082P00AtanArgument_exact q11EdgeS001G019082P00LogValue_exact q11EdgeS001G019082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P00U = N3.frac (673614178031960323719) (313151729055571405000) := rfl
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
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (673614178031960323719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673614178031960323719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P00LogValue.lo = N3.frac (421742526573) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G019082P00LogValue.hi = N3.frac (843485053147) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (421742526573 : Int) * (549755813888 : Int) = (421742526573 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.lo) = N3.frac (421742526573) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (843485053147 : Int) * (1099511627776 : Int) = (843485053147 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.hi) = N3.frac (843485053147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P00AtanValue.lo = N3.frac (418451745217) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G019082P00AtanValue.hi = N3.frac (836903490435) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((421742526573 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128013287315 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.lo) - (1 : Rat)) = N3.frac (-128013287315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34431396735476023067334934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673614178031960323719 : Int) * (-128013287315 : Int) * (34431396735476023067334934528000 : Int) = (-17246313062372579634584151264897 : Int) * 313151729055571405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.lo) - (1 : Rat))) = N3.frac (-17246313062372579634584151264897) (34431396735476023067334934528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537990573991812860427108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (418451745217 : Int) * (537990573991812860427108352 : Int) = (85471128014977453432578125 : Int) * 62630345811114281 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P00AtanValue.lo) = N3.frac (85471128014977453432578125) (537990573991812860427108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34431396735476023067334934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537990573991812860427108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34431396735476023067334934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17246313062372579634584151264897 : Int) * 537990573991812860427108352 + (85471128014977453432578125 : Int) * 34431396735476023067334934528000) * (34431396735476023067334934528000 : Int) = (-11776160869414022614899151264897 : Int) * 34431396735476023067334934528000 * 537990573991812860427108352 := rfl
  have hBridge57 : ((q11EdgeS001G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P00AtanValue.lo)) = N3.frac (-11776160869414022614899151264897) (34431396735476023067334934528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((843485053147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256026574629 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.hi) - (1 : Rat)) = N3.frac (-256026574629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673614178031960323719 : Int) * (-256026574629 : Int) * (344313967354760230673349345280000 : Int) = (-172463130623052182167809552325251 : Int) * 313151729055571405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.hi) - (1 : Rat))) = N3.frac (-172463130623052182167809552325251) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (836903490435 : Int) * (1075981147983625720854216704 : Int) = (170942256030159162502734375 : Int) * 62630345811114281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P00AtanValue.hi) = N3.frac (170942256030159162502734375) (1075981147983625720854216704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-172463130623052182167809552325251 : Int) * 1075981147983625720854216704 + (170942256030159162502734375 : Int) * 344313967354760230673349345280000) * (344313967354760230673349345280000 : Int) = (-117761608693401250166934552325251 : Int) * 344313967354760230673349345280000 * 1075981147983625720854216704 := rfl
  have hBridge77 : ((q11EdgeS001G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P00AtanValue.hi)) = N3.frac (-117761608693401250166934552325251) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34431396735476023067334934528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-376052877145 : Int) * 34431396735476023067334934528000 ≤ (-11776160869414022614899151264897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15271589045848399276852723580928 rfl
  have hInt80 : (-11776160869414022614899151264897 : Int) * 1099511627776 < ((-376052877145 : Int)+1) * 34431396735476023067334934528000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19159807689627623790482210947071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P00AtanValue.lo))) = N3.frac (-376052877145) 1099511627776 := root129_rdn_cert (-376052877145 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344313967354760230673349345280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-376052877142 : Int)-1) * 344313967354760230673349345280000 < (-117761608693401250166934552325251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276600640667780145704754137268223 rfl
  have hInt84 : (-117761608693401250166934552325251 : Int) * 1099511627776 ≤ (-376052877142 : Int) * 344313967354760230673349345280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67713326686980084968595208011776 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P00AtanValue.hi))) = N3.frac (-376052877142) 1099511627776 := root129_rup_cert (-376052877142 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P00.g.lo = N3.frac (-376052877145) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-376052877145 : Int) * 1099511627776 = (-376052877145 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P00AtanValue.lo))) = q11EdgeS001G019082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P00.g.hi = N3.frac (-188026438571) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-376052877142 : Int) * 549755813888 = (-188026438571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P00AtanValue.hi))) = q11EdgeS001G019082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P00.l.lo = N3.frac (421742526573) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (421742526573 : Int) * 549755813888 = (421742526573 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.lo) = q11EdgeS001G019082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P00.l.hi = N3.frac (843485053147) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (843485053147 : Int) * 1099511627776 = (843485053147 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P00LogValue.hi) = q11EdgeS001G019082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P00.a.lo = N3.frac (418451745217) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (418451745217 : Int) * 274877906944 = (418451745217 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G019082P00AtanValue.lo = q11EdgeS001G019082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P00.a.hi = N3.frac (836903490435) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836903490435 : Int) * 549755813888 = (836903490435 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G019082P00AtanValue.hi = q11EdgeS001G019082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P00_exact : edge (q11EdgeS001G019082X - pinnedEdge 0) q11EdgeS001G019082Y = q11EdgeS001G019082P00 := by
  rw [q11EdgeS001G019082P00U_exact]
  exact q11EdgeS001G019082P00AtU_exact

end Li2Lean.P0.Q11Data
end
