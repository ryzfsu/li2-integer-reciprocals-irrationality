/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082F01U : Rat := ((4893065007522723015661 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082F01LogArgument : Rat := ((23990964544371267880747568500355730051266921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082F01AtanArgument : Rat := ((4893065007522723015661 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082F01U_exact : q11EdgeS002G020082X + frequencyEdge 1 = q11EdgeS002G020082F01U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 2 + (3 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (4893065007522723015661 : Int) * 1257456665819175445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G020082X + frequencyEdge 1) = N3.frac (4893065007522723015661) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082F01U = N3.frac (4893065007522723015661) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4893065007522723015661 : Int) * 1257456665819175445000 = (4893065007522723015661 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X + frequencyEdge 1) = q11EdgeS002G020082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082F01LogArgument_exact : q11EdgeS002G020082F01U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082F01LogArgument := by
  have hBridge1 : q11EdgeS002G020082F01U = N3.frac (4893065007522723015661) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4893065007522723015661 : Int) * (4893065007522723015661 : Int) * (1581197266413077471910230259690948025000000 : Int) = (23942085167843345441841943500355730051266921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082F01U * q11EdgeS002G020082F01U) = N3.frac (23942085167843345441841943500355730051266921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01U ^ 2) = (q11EdgeS002G020082F01U * q11EdgeS002G020082F01U) := pow_two q11EdgeS002G020082F01U
  have hBridge8 : (q11EdgeS002G020082F01U ^ 2) = N3.frac (23942085167843345441841943500355730051266921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23942085167843345441841943500355730051266921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (23990964544371267880747568500355730051266921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082F01U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (23990964544371267880747568500355730051266921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082F01LogArgument = N3.frac (23990964544371267880747568500355730051266921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23990964544371267880747568500355730051266921 : Int) * 1581197266413077471910230259690948025000000 = (23990964544371267880747568500355730051266921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082F01U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082F01AtanArgument_exact : q11EdgeS002G020082F01U / q11EdgeS002G020082Y = q11EdgeS002G020082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G020082F01U = N3.frac (4893065007522723015661) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4893065007522723015661 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (4893065007522723015661 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082F01U / q11EdgeS002G020082Y) = N3.frac (4893065007522723015661) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082F01AtanArgument = N3.frac (4893065007522723015661) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4893065007522723015661 : Int) * 221086807675000000000 = (4893065007522723015661 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082F01U / q11EdgeS002G020082Y) = q11EdgeS002G020082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082F01LogK : Int := 4
def q11EdgeS002G020082F01LogDown : Rat := ((1042657083275 : Rat) / 1099511627776)
def q11EdgeS002G020082F01LogUp : Rat := ((260664270819 : Rat) / 274877906944)
def q11EdgeS002G020082F01LogY : Rat := ((-56854544501 : Rat) / 2142168711051)
theorem q11EdgeS002G020082F01LogK_exact : logRed q11EdgeS002G020082F01LogArgument = q11EdgeS002G020082F01LogK := by
  have hBridge1 : q11EdgeS002G020082F01LogArgument = N3.frac (23990964544371267880747568500355730051266921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (149035829681448607896928763031418909891481 : Int) * 23990964544371267880747568500355730051266921 + (-2261269597208188604806530275138403027917067 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082F01LogArgument.num = (23990964544371267880747568500355730051266921 : Int) ∧ q11EdgeS002G020082F01LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (149035829681448607896928763031418909891481) (-2261269597208188604806530275138403027917067) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23990964544371267880747568500355730051266921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23990964544371267880747568500355730051266921 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23990964544371267880747568500355730051266921 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25299156262609239550563684155055168400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23990964544371267880747568500355730051266921 : Int) * 1 * (25299156262609239550563684155055168400000000 : Int) = (23990964544371267880747568500355730051266921 : Int) * 1581197266413077471910230259690948025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082F01LogArgument / pow2z (4 : Int)) = N3.frac (23990964544371267880747568500355730051266921) (25299156262609239550563684155055168400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25299156262609239550563684155055168400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25299156262609239550563684155055168399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23990964544371267880747568500355730051266921 : Int) * 3 ≤ (4 : Int) * 25299156262609239550563684155055168400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29223731417323154560012031119153483446199237 rfl
  have hBridge42 : (q11EdgeS002G020082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25299156262609239550563684155055168400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25299156262609239550563684155055168399999999 rfl
  have hInt45 : (2 : Int) * 25299156262609239550563684155055168400000000 ≤ (23990964544371267880747568500355730051266921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21374581107895324541115337190956853353800763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G020082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G020082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23990964544371267880747568500355730051266921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G020082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G020082F01LogDown_exact : rdn (q11EdgeS002G020082F01LogArgument / pow2z q11EdgeS002G020082F01LogK) = q11EdgeS002G020082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogArgument = N3.frac (23990964544371267880747568500355730051266921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25299156262609239550563684155055168400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23990964544371267880747568500355730051266921 : Int) * 1 * (25299156262609239550563684155055168400000000 : Int) = (23990964544371267880747568500355730051266921 : Int) * 1581197266413077471910230259690948025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F01LogArgument / pow2z q11EdgeS002G020082F01LogK) = N3.frac (23990964544371267880747568500355730051266921) (25299156262609239550563684155055168400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25299156262609239550563684155055168400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1042657083275 : Int) * 25299156262609239550563684155055168400000000 ≤ (23990964544371267880747568500355730051266921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7355275189202090332037253059383729773597696 rfl
  have hInt18 : (23990964544371267880747568500355730051266921 : Int) * 1099511627776 < ((1042657083275 : Int)+1) * 25299156262609239550563684155055168400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17943881073407149218526431095671438626402303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082F01LogArgument / pow2z q11EdgeS002G020082F01LogK)) = N3.frac (1042657083275) 1099511627776 := root129_rdn_cert (1042657083275 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F01LogDown = N3.frac (1042657083275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042657083275 : Int) * 1099511627776 = (1042657083275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082F01LogArgument / pow2z q11EdgeS002G020082F01LogK)) = q11EdgeS002G020082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F01LogUp_exact : rup (q11EdgeS002G020082F01LogArgument / pow2z q11EdgeS002G020082F01LogK) = q11EdgeS002G020082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogArgument = N3.frac (23990964544371267880747568500355730051266921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25299156262609239550563684155055168400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23990964544371267880747568500355730051266921 : Int) * 1 * (25299156262609239550563684155055168400000000 : Int) = (23990964544371267880747568500355730051266921 : Int) * 1581197266413077471910230259690948025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F01LogArgument / pow2z q11EdgeS002G020082F01LogK) = N3.frac (23990964544371267880747568500355730051266921) (25299156262609239550563684155055168400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25299156262609239550563684155055168400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1042657083276 : Int)-1) * 25299156262609239550563684155055168400000000 < (23990964544371267880747568500355730051266921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7355275189202090332037253059383729773597695 rfl
  have hInt18 : (23990964544371267880747568500355730051266921 : Int) * 1099511627776 ≤ (1042657083276 : Int) * 25299156262609239550563684155055168400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17943881073407149218526431095671438626402304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082F01LogArgument / pow2z q11EdgeS002G020082F01LogK)) = N3.frac (1042657083276) 1099511627776 := root129_rup_cert (1042657083276 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F01LogUp = N3.frac (260664270819) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042657083276 : Int) * 274877906944 = (260664270819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082F01LogArgument / pow2z q11EdgeS002G020082F01LogK)) = q11EdgeS002G020082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F01LogY_exact : logCoordinate q11EdgeS002G020082F01LogDown = q11EdgeS002G020082F01LogY := by
  have hBridge1 : q11EdgeS002G020082F01LogDown = N3.frac (1042657083275) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1042657083275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-56854544501 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082F01LogDown - (1 : Rat)) = N3.frac (-56854544501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1042657083275 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2142168711051 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082F01LogDown + (1 : Rat)) = N3.frac (2142168711051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-56854544501 : Int) * 1099511627776 * (2142168711051 : Int) = (-56854544501 : Int) * 1099511627776 * (2142168711051 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082F01LogDown - (1 : Rat)) / (q11EdgeS002G020082F01LogDown + (1 : Rat))) = N3.frac (-56854544501) (2142168711051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082F01LogDown = ((q11EdgeS002G020082F01LogDown - (1 : Rat)) / (q11EdgeS002G020082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082F01LogDown = N3.frac (-56854544501) (2142168711051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt23 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-56854544501 : Int) * 2142168711051 = (-56854544501 : Int) * 2142168711051 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082F01LogDown = q11EdgeS002G020082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082F01LogH0 : Rat := ((261203020914760671787311214654787925009626387030575610485100694410162262147557627260562679475978583568628182356724554930850404 : Rat) / 261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795)
def q11EdgeS002G020082F01LogH1 : Rat := ((18977159092284610337612800224892630819090125281938106741168326432380792361635855711841783444823447609 : Rat) / 56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795)
def q11EdgeS002G020082F01LogH2 : Rat := ((2481475998896197910290564129843843355681130099262707676377502833078156333344 : Rat) / 12401136977676451104500923707639618545312411381011055918597776573079640237795)
def q11EdgeS002G020082F01LogH3 : Rat := ((77254560528701835361224873278228842574150593434157 : Rat) / 540485636467347028268083742681780100772918248036159)
def q11EdgeS002G020082F01LogH4 : Rat := ((1870623948360691693660060 : Rat) / 16825918217554976674923537)
def q11EdgeS002G020082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F01LogP1 : Rat := ((3232439230416189339001 : Rat) / 4588886786605902729524601)
def q11EdgeS002G020082F01LogP2 : Rat := ((10448663378333606393162416384358089299678001 : Rat) / 21057881940286247854600665299290133796347464209201)
def q11EdgeS002G020082F01LogP3 : Rat := ((33774669409538503637509617712028620021164322341699548238331017001 : Rat) / 96632236189686631983124080838750274379057751020865370794268388881140053801)
def q11EdgeS002G020082F01LogP4 : Rat := ((109174566393729852689916912588017916144524379147077658544654600520080649207082283356001 : Rat) / 443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401)
def q11EdgeS002G020082F01LogP5 : Rat := ((352900151374769292480135669391967561756028825599342811079038396391601671093147242778620218596981840156695001 : Rat) / 2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001)
def q11EdgeS002G020082F01LogP6 : Rat := ((1140728293723615973946152606731086297674680911984219248503255135375489893935965854763890159936859279072782268045704760730951034001 : Rat) / 9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601)
theorem q11EdgeS002G020082F01LogH6_exact : hsum (q11EdgeS002G020082F01LogY ^ 2) 6 0 = q11EdgeS002G020082F01LogH6 := by
  have hBridge1 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt2 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge6 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge8 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082F01LogH5_exact : hsum (q11EdgeS002G020082F01LogY ^ 2) 5 1 = q11EdgeS002G020082F01LogH5 := by
  have hBridge1 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt2 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge6 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge8 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3232439230416189339001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4588886786605902729524601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH6)) = q11EdgeS002G020082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 5 0 q11EdgeS002G020082F01LogH6 q11EdgeS002G020082F01LogH5 q11EdgeS002G020082F01LogH6_exact hBridge32
theorem q11EdgeS002G020082F01LogH4_exact : hsum (q11EdgeS002G020082F01LogY ^ 2) 4 2 = q11EdgeS002G020082F01LogH4 := by
  have hBridge1 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt2 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge6 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge8 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogH4 = N3.frac (1870623948360691693660060) (16825918217554976674923537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50477754652664930024770611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3232439230416189339001 : Int) * (1 : Int) * (50477754652664930024770611 : Int) = (3232439230416189339001 : Int) * 4588886786605902729524601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH5) = N3.frac (3232439230416189339001) (50477754652664930024770611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50477754652664930024770611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16825918217554976674923537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50477754652664930024770611 + (3232439230416189339001 : Int) * 9) * (16825918217554976674923537 : Int) = (1870623948360691693660060 : Int) * 9 * 50477754652664930024770611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH5)) = N3.frac (1870623948360691693660060) (16825918217554976674923537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16825918217554976674923537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16825918217554976674923537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1870623948360691693660060 : Int) * 16825918217554976674923537 = (1870623948360691693660060 : Int) * 16825918217554976674923537 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH5)) = q11EdgeS002G020082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 4 1 q11EdgeS002G020082F01LogH5 q11EdgeS002G020082F01LogH4 q11EdgeS002G020082F01LogH5_exact hBridge32
theorem q11EdgeS002G020082F01LogH3_exact : hsum (q11EdgeS002G020082F01LogY ^ 2) 3 3 = q11EdgeS002G020082F01LogH3 := by
  have hBridge1 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt2 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge6 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge8 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogH3 = N3.frac (77254560528701835361224873278228842574150593434157) (540485636467347028268083742681780100772918248036159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F01LogH4 = N3.frac (1870623948360691693660060) (16825918217554976674923537) := rfl
  have hInt19 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16825918217554976674923537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77212233781049575466869106097397157253274035433737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3232439230416189339001 : Int) * (1870623948360691693660060 : Int) * (77212233781049575466869106097397157253274035433737 : Int) = (6046678236037127765109597261669331553794000060 : Int) * 4588886786605902729524601 * 16825918217554976674923537 := rfl
  have hBridge23 : ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH4) = N3.frac (6046678236037127765109597261669331553794000060) (77212233781049575466869106097397157253274035433737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77212233781049575466869106097397157253274035433737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (540485636467347028268083742681780100772918248036159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77212233781049575466869106097397157253274035433737 + (6046678236037127765109597261669331553794000060 : Int) * 7) * (540485636467347028268083742681780100772918248036159 : Int) = (77254560528701835361224873278228842574150593434157 : Int) * 7 * 77212233781049575466869106097397157253274035433737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH4)) = N3.frac (77254560528701835361224873278228842574150593434157) (540485636467347028268083742681780100772918248036159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (540485636467347028268083742681780100772918248036159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540485636467347028268083742681780100772918248036159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77254560528701835361224873278228842574150593434157 : Int) * 540485636467347028268083742681780100772918248036159 = (77254560528701835361224873278228842574150593434157 : Int) * 540485636467347028268083742681780100772918248036159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH4)) = q11EdgeS002G020082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 3 2 q11EdgeS002G020082F01LogH4 q11EdgeS002G020082F01LogH3 q11EdgeS002G020082F01LogH4_exact hBridge32
theorem q11EdgeS002G020082F01LogH2_exact : hsum (q11EdgeS002G020082F01LogY ^ 2) 2 4 = q11EdgeS002G020082F01LogH2 := by
  have hBridge1 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt2 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge6 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge8 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogH2 = N3.frac (2481475998896197910290564129843843355681130099262707676377502833078156333344) (12401136977676451104500923707639618545312411381011055918597776573079640237795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F01LogH3 = N3.frac (77254560528701835361224873278228842574150593434157) (540485636467347028268083742681780100772918248036159) := rfl
  have hInt19 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (540485636467347028268083742681780100772918248036159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2480227395535290220900184741527923709062482276202211183719555314615928047559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3232439230416189339001 : Int) * (77254560528701835361224873278228842574150593434157 : Int) * (2480227395535290220900184741527923709062482276202211183719555314615928047559 : Int) = (249720672181537878075877663183929323729564612099298531589503692445657157 : Int) * 4588886786605902729524601 * 540485636467347028268083742681780100772918248036159 := rfl
  have hBridge23 : ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH3) = N3.frac (249720672181537878075877663183929323729564612099298531589503692445657157) (2480227395535290220900184741527923709062482276202211183719555314615928047559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2480227395535290220900184741527923709062482276202211183719555314615928047559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12401136977676451104500923707639618545312411381011055918597776573079640237795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2480227395535290220900184741527923709062482276202211183719555314615928047559 + (249720672181537878075877663183929323729564612099298531589503692445657157 : Int) * 5) * (12401136977676451104500923707639618545312411381011055918597776573079640237795 : Int) = (2481475998896197910290564129843843355681130099262707676377502833078156333344 : Int) * 5 * 2480227395535290220900184741527923709062482276202211183719555314615928047559 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH3)) = N3.frac (2481475998896197910290564129843843355681130099262707676377502833078156333344) (12401136977676451104500923707639618545312411381011055918597776573079640237795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12401136977676451104500923707639618545312411381011055918597776573079640237795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12401136977676451104500923707639618545312411381011055918597776573079640237795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2481475998896197910290564129843843355681130099262707676377502833078156333344 : Int) * 12401136977676451104500923707639618545312411381011055918597776573079640237795 = (2481475998896197910290564129843843355681130099262707676377502833078156333344 : Int) * 12401136977676451104500923707639618545312411381011055918597776573079640237795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH3)) = q11EdgeS002G020082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 2 3 q11EdgeS002G020082F01LogH3 q11EdgeS002G020082F01LogH2 q11EdgeS002G020082F01LogH3_exact hBridge32
theorem q11EdgeS002G020082F01LogH1_exact : hsum (q11EdgeS002G020082F01LogY ^ 2) 1 5 = q11EdgeS002G020082F01LogH1 := by
  have hBridge1 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt2 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge6 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge8 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogH1 = N3.frac (18977159092284610337612800224892630819090125281938106741168326432380792361635855711841783444823447609) (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F01LogH2 = N3.frac (2481475998896197910290564129843843355681130099262707676377502833078156333344) (12401136977676451104500923707639618545312411381011055918597776573079640237795) := rfl
  have hInt19 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12401136977676451104500923707639618545312411381011055918597776573079640237795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3232439230416189339001 : Int) * (2481475998896197910290564129843843355681130099262707676377502833078156333344 : Int) * (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 : Int) = (8021220368168270678794695006033960417925638207140885643285616272359015714219905407666181175949344 : Int) * 4588886786605902729524601 * 12401136977676451104500923707639618545312411381011055918597776573079640237795 := rfl
  have hBridge23 : ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH2) = N3.frac (8021220368168270678794695006033960417925638207140885643285616272359015714219905407666181175949344) (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 + (8021220368168270678794695006033960417925638207140885643285616272359015714219905407666181175949344 : Int) * 3) * (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 : Int) = (18977159092284610337612800224892630819090125281938106741168326432380792361635855711841783444823447609 : Int) * 3 * 56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH2)) = N3.frac (18977159092284610337612800224892630819090125281938106741168326432380792361635855711841783444823447609) (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18977159092284610337612800224892630819090125281938106741168326432380792361635855711841783444823447609 : Int) * 56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 = (18977159092284610337612800224892630819090125281938106741168326432380792361635855711841783444823447609 : Int) * 56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH2)) = q11EdgeS002G020082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 1 4 q11EdgeS002G020082F01LogH2 q11EdgeS002G020082F01LogH1 q11EdgeS002G020082F01LogH2_exact hBridge32
theorem q11EdgeS002G020082F01LogH0_exact : hsum (q11EdgeS002G020082F01LogY ^ 2) 0 6 = q11EdgeS002G020082F01LogH0 := by
  have hBridge1 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt2 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge6 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge8 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F01LogH0 = N3.frac (261203020914760671787311214654787925009626387030575610485100694410162262147557627260562679475978583568628182356724554930850404) (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F01LogH1 = N3.frac (18977159092284610337612800224892630819090125281938106741168326432380792361635855711841783444823447609) (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795) := rfl
  have hInt19 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3232439230416189339001 : Int) * (18977159092284610337612800224892630819090125281938106741168326432380792361635855711841783444823447609 : Int) * (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 : Int) = (61342513531750056079297909132471685171408682033744587115416053802273843500606045473294812899984294655375356485535663898609 : Int) * 4588886786605902729524601 * 56907413615749326200802016589659790576016598931192897566575122448325300037764907419302351790942494795 := rfl
  have hBridge23 : ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH1) = N3.frac (61342513531750056079297909132471685171408682033744587115416053802273843500606045473294812899984294655375356485535663898609) (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 + (61342513531750056079297909132471685171408682033744587115416053802273843500606045473294812899984294655375356485535663898609 : Int) * 1) * (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 : Int) = (261203020914760671787311214654787925009626387030575610485100694410162262147557627260562679475978583568628182356724554930850404 : Int) * 1 * 261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH1)) = N3.frac (261203020914760671787311214654787925009626387030575610485100694410162262147557627260562679475978583568628182356724554930850404) (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261203020914760671787311214654787925009626387030575610485100694410162262147557627260562679475978583568628182356724554930850404 : Int) * 261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 = (261203020914760671787311214654787925009626387030575610485100694410162262147557627260562679475978583568628182356724554930850404 : Int) * 261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F01LogY ^ 2) * q11EdgeS002G020082F01LogH1)) = q11EdgeS002G020082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 0 5 q11EdgeS002G020082F01LogH1 q11EdgeS002G020082F01LogH0 q11EdgeS002G020082F01LogH1_exact hBridge32
theorem q11EdgeS002G020082F01LogP0_exact : (q11EdgeS002G020082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F01LogP0 := by
  have hBridge1 : q11EdgeS002G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082F01LogP1_exact : (q11EdgeS002G020082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F01LogP1 := by
  have hBridge1 : q11EdgeS002G020082F01LogP1 = N3.frac (3232439230416189339001) (4588886786605902729524601) := rfl
  have hBridge2 : q11EdgeS002G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt4 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge8 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge10 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3232439230416189339001 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 1 * 4588886786605902729524601 := rfl
  have hBridge15 : (q11EdgeS002G020082F01LogP0 * (q11EdgeS002G020082F01LogY ^ 2)) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3232439230416189339001 : Int) * 4588886786605902729524601 = (3232439230416189339001 : Int) * 4588886786605902729524601 := rfl
  have hBridge19 : (q11EdgeS002G020082F01LogP0 * (q11EdgeS002G020082F01LogY ^ 2)) = q11EdgeS002G020082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 0 q11EdgeS002G020082F01LogP0 q11EdgeS002G020082F01LogP1 q11EdgeS002G020082F01LogP0_exact hBridge19
theorem q11EdgeS002G020082F01LogP2_exact : (q11EdgeS002G020082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F01LogP2 := by
  have hBridge1 : q11EdgeS002G020082F01LogP2 = N3.frac (10448663378333606393162416384358089299678001) (21057881940286247854600665299290133796347464209201) := rfl
  have hBridge2 : q11EdgeS002G020082F01LogP1 = N3.frac (3232439230416189339001) (4588886786605902729524601) := rfl
  have hBridge3 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt4 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge8 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge10 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge9.trans hBridge8
  have hInt11 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21057881940286247854600665299290133796347464209201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3232439230416189339001 : Int) * (3232439230416189339001 : Int) * (21057881940286247854600665299290133796347464209201 : Int) = (10448663378333606393162416384358089299678001 : Int) * 4588886786605902729524601 * 4588886786605902729524601 := rfl
  have hBridge15 : (q11EdgeS002G020082F01LogP1 * (q11EdgeS002G020082F01LogY ^ 2)) = N3.frac (10448663378333606393162416384358089299678001) (21057881940286247854600665299290133796347464209201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21057881940286247854600665299290133796347464209201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21057881940286247854600665299290133796347464209201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10448663378333606393162416384358089299678001 : Int) * 21057881940286247854600665299290133796347464209201 = (10448663378333606393162416384358089299678001 : Int) * 21057881940286247854600665299290133796347464209201 := rfl
  have hBridge19 : (q11EdgeS002G020082F01LogP1 * (q11EdgeS002G020082F01LogY ^ 2)) = q11EdgeS002G020082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 1 q11EdgeS002G020082F01LogP1 q11EdgeS002G020082F01LogP2 q11EdgeS002G020082F01LogP1_exact hBridge19
theorem q11EdgeS002G020082F01LogP3_exact : (q11EdgeS002G020082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F01LogP3 := by
  have hBridge1 : q11EdgeS002G020082F01LogP3 = N3.frac (33774669409538503637509617712028620021164322341699548238331017001) (96632236189686631983124080838750274379057751020865370794268388881140053801) := rfl
  have hBridge2 : q11EdgeS002G020082F01LogP2 = N3.frac (10448663378333606393162416384358089299678001) (21057881940286247854600665299290133796347464209201) := rfl
  have hBridge3 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt4 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge8 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge10 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge9.trans hBridge8
  have hInt11 : (21057881940286247854600665299290133796347464209201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96632236189686631983124080838750274379057751020865370794268388881140053801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10448663378333606393162416384358089299678001 : Int) * (3232439230416189339001 : Int) * (96632236189686631983124080838750274379057751020865370794268388881140053801 : Int) = (33774669409538503637509617712028620021164322341699548238331017001 : Int) * 21057881940286247854600665299290133796347464209201 * 4588886786605902729524601 := rfl
  have hBridge15 : (q11EdgeS002G020082F01LogP2 * (q11EdgeS002G020082F01LogY ^ 2)) = N3.frac (33774669409538503637509617712028620021164322341699548238331017001) (96632236189686631983124080838750274379057751020865370794268388881140053801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96632236189686631983124080838750274379057751020865370794268388881140053801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96632236189686631983124080838750274379057751020865370794268388881140053801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33774669409538503637509617712028620021164322341699548238331017001 : Int) * 96632236189686631983124080838750274379057751020865370794268388881140053801 = (33774669409538503637509617712028620021164322341699548238331017001 : Int) * 96632236189686631983124080838750274379057751020865370794268388881140053801 := rfl
  have hBridge19 : (q11EdgeS002G020082F01LogP2 * (q11EdgeS002G020082F01LogY ^ 2)) = q11EdgeS002G020082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 2 q11EdgeS002G020082F01LogP2 q11EdgeS002G020082F01LogP3 q11EdgeS002G020082F01LogP2_exact hBridge19
theorem q11EdgeS002G020082F01LogP4_exact : (q11EdgeS002G020082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F01LogP4 := by
  have hBridge1 : q11EdgeS002G020082F01LogP4 = N3.frac (109174566393729852689916912588017916144524379147077658544654600520080649207082283356001) (443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401) := rfl
  have hBridge2 : q11EdgeS002G020082F01LogP3 = N3.frac (33774669409538503637509617712028620021164322341699548238331017001) (96632236189686631983124080838750274379057751020865370794268388881140053801) := rfl
  have hBridge3 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt4 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge8 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge10 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge9.trans hBridge8
  have hInt11 : (96632236189686631983124080838750274379057751020865370794268388881140053801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33774669409538503637509617712028620021164322341699548238331017001 : Int) * (3232439230416189339001 : Int) * (443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401 : Int) = (109174566393729852689916912588017916144524379147077658544654600520080649207082283356001 : Int) * 96632236189686631983124080838750274379057751020865370794268388881140053801 * 4588886786605902729524601 := rfl
  have hBridge15 : (q11EdgeS002G020082F01LogP3 * (q11EdgeS002G020082F01LogY ^ 2)) = N3.frac (109174566393729852689916912588017916144524379147077658544654600520080649207082283356001) (443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109174566393729852689916912588017916144524379147077658544654600520080649207082283356001 : Int) * 443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401 = (109174566393729852689916912588017916144524379147077658544654600520080649207082283356001 : Int) * 443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401 := rfl
  have hBridge19 : (q11EdgeS002G020082F01LogP3 * (q11EdgeS002G020082F01LogY ^ 2)) = q11EdgeS002G020082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 3 q11EdgeS002G020082F01LogP3 q11EdgeS002G020082F01LogP4 q11EdgeS002G020082F01LogP3_exact hBridge19
theorem q11EdgeS002G020082F01LogP5_exact : (q11EdgeS002G020082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F01LogP5 := by
  have hBridge1 : q11EdgeS002G020082F01LogP5 = N3.frac (352900151374769292480135669391967561756028825599342811079038396391601671093147242778620218596981840156695001) (2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001) := rfl
  have hBridge2 : q11EdgeS002G020082F01LogP4 = N3.frac (109174566393729852689916912588017916144524379147077658544654600520080649207082283356001) (443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401) := rfl
  have hBridge3 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt4 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge8 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge10 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge9.trans hBridge8
  have hInt11 : (443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109174566393729852689916912588017916144524379147077658544654600520080649207082283356001 : Int) * (3232439230416189339001 : Int) * (2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001 : Int) = (352900151374769292480135669391967561756028825599342811079038396391601671093147242778620218596981840156695001 : Int) * 443434391811033710655600129270076290202726744918386214804481473623314026268297979890667676293058401 * 4588886786605902729524601 := rfl
  have hBridge15 : (q11EdgeS002G020082F01LogP4 * (q11EdgeS002G020082F01LogY ^ 2)) = N3.frac (352900151374769292480135669391967561756028825599342811079038396391601671093147242778620218596981840156695001) (2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352900151374769292480135669391967561756028825599342811079038396391601671093147242778620218596981840156695001 : Int) * 2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001 = (352900151374769292480135669391967561756028825599342811079038396391601671093147242778620218596981840156695001 : Int) * 2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001 := rfl
  have hBridge19 : (q11EdgeS002G020082F01LogP4 * (q11EdgeS002G020082F01LogY ^ 2)) = q11EdgeS002G020082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 4 q11EdgeS002G020082F01LogP4 q11EdgeS002G020082F01LogP5 q11EdgeS002G020082F01LogP4_exact hBridge19
theorem q11EdgeS002G020082F01LogP6_exact : (q11EdgeS002G020082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F01LogP6 := by
  have hBridge1 : q11EdgeS002G020082F01LogP6 = N3.frac (1140728293723615973946152606731086297674680911984219248503255135375489893935965854763890159936859279072782268045704760730951034001) (9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601) := rfl
  have hBridge2 : q11EdgeS002G020082F01LogP5 = N3.frac (352900151374769292480135669391967561756028825599342811079038396391601671093147242778620218596981840156695001) (2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001) := rfl
  have hBridge3 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hInt4 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge8 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge10 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge9.trans hBridge8
  have hInt11 : (2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (352900151374769292480135669391967561756028825599342811079038396391601671093147242778620218596981840156695001 : Int) * (3232439230416189339001 : Int) * (9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601 : Int) = (1140728293723615973946152606731086297674680911984219248503255135375489893935965854763890159936859279072782268045704760730951034001 : Int) * 2034870221308277312191417533083029506424324506612014539464820350828779129642002762714982218153859215121866028573291059223001 * 4588886786605902729524601 := rfl
  have hBridge15 : (q11EdgeS002G020082F01LogP5 * (q11EdgeS002G020082F01LogY ^ 2)) = N3.frac (1140728293723615973946152606731086297674680911984219248503255135375489893935965854763890159936859279072782268045704760730951034001) (9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140728293723615973946152606731086297674680911984219248503255135375489893935965854763890159936859279072782268045704760730951034001 : Int) * 9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601 = (1140728293723615973946152606731086297674680911984219248503255135375489893935965854763890159936859279072782268045704760730951034001 : Int) * 9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601 := rfl
  have hBridge19 : (q11EdgeS002G020082F01LogP5 * (q11EdgeS002G020082F01LogY ^ 2)) = q11EdgeS002G020082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01LogY ^ 2) 5 q11EdgeS002G020082F01LogP5 q11EdgeS002G020082F01LogP6 q11EdgeS002G020082F01LogP5_exact hBridge19
def q11EdgeS002G020082F01LogPositive : QI := ⟨((186882270535 : Rat) / 68719476736), ((1495058164281 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082F01LogPositive_exact : logPos q11EdgeS002G020082F01LogArgument q11EdgeS002G020082F01LogK = q11EdgeS002G020082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082F01LogArgument q11EdgeS002G020082F01LogK q11EdgeS002G020082F01LogDown q11EdgeS002G020082F01LogUp q11EdgeS002G020082F01LogY q11EdgeS002G020082F01LogH0 q11EdgeS002G020082F01LogP6 q11EdgeS002G020082F01LogPositive
    q11EdgeS002G020082F01LogDown_exact q11EdgeS002G020082F01LogUp_exact q11EdgeS002G020082F01LogY_exact q11EdgeS002G020082F01LogH0_exact q11EdgeS002G020082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F01LogDown = N3.frac (1042657083275) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082F01LogUp = N3.frac (260664270819) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G020082F01LogY = N3.frac (-56854544501) (2142168711051) := rfl
  have hBridge7 : q11EdgeS002G020082F01LogH0 = N3.frac (261203020914760671787311214654787925009626387030575610485100694410162262147557627260562679475978583568628182356724554930850404) (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795) := rfl
  have hBridge8 : q11EdgeS002G020082F01LogP6 = N3.frac (1140728293723615973946152606731086297674680911984219248503255135375489893935965854763890159936859279072782268045704760730951034001) (9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1042657083275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042657083274 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2142168711051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2142168711050 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-56854544501 : Int) * 1 < (0 : Int) * 2142168711051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56854544500 rfl
  have hBridge16 : q11EdgeS002G020082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082F01LogY) = N3.frac (56854544501) (2142168711051) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56854544501) (2142168711051))
  have hInt18 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-56854544501 : Int) * (261203020914760671787311214654787925009626387030575610485100694410162262147557627260562679475978583568628182356724554930850404 : Int) * (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 : Int) = (-14850578776393894341896340660727003435177254274813710293970399627808572279899142947547631582566823740025518381323139264915453271991828404 : Int) * 2142168711051 * 261141678401228921731231916745655453324454978348541865897985278356359988304057021215089384663078599273972807000239019266951795 := rfl
  have hBridge22 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0) = N3.frac (-14850578776393894341896340660727003435177254274813710293970399627808572279899142947547631582566823740025518381323139264915453271991828404) (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14850578776393894341896340660727003435177254274813710293970399627808572279899142947547631582566823740025518381323139264915453271991828404 : Int) * (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 : Int) = (-29701157552787788683792681321454006870354508549627420587940799255617144559798285895095263165133647480051036762646278529830906543983656808 : Int) * 1 * 559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) = N3.frac (-29701157552787788683792681321454006870354508549627420587940799255617144559798285895095263165133647480051036762646278529830906543983656808) (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20003119578331705976286548175461733787885247986034337987049391363390530910348465299133337283700416991039312529416452204539295124313773277614678634838330214238651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56854544501 : Int) * (1140728293723615973946152606731086297674680911984219248503255135375489893935965854763890159936859279072782268045704760730951034001 : Int) * (20003119578331705976286548175461733787885247986034337987049391363390530910348465299133337283700416991039312529416452204539295124313773277614678634838330214238651 : Int) = (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501 : Int) * 2142168711051 * 9337789071019382811657806746887540382805070028170754761627494833924650986006446295651738012255085333666001425132143166597467785914879988429174547601 := rfl
  have hBridge32 : ((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) = N3.frac (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501) (20003119578331705976286548175461733787885247986034337987049391363390530910348465299133337283700416991039312529416452204539295124313773277614678634838330214238651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2142168711051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-56854544501 : Int) * (-56854544501 : Int) * (4588886786605902729524601 : Int) = (3232439230416189339001 : Int) * 2142168711051 * 2142168711051 := rfl
  have hBridge37 : (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) = N3.frac (3232439230416189339001) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082F01LogY ^ 2) = (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogY) := pow_two q11EdgeS002G020082F01LogY
  have hBridge39 : (q11EdgeS002G020082F01LogY ^ 2) = N3.frac (3232439230416189339001) (4588886786605902729524601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4588886786605902729524601 - (3232439230416189339001 : Int) * 1) * (4588886786605902729524601 : Int) = (4585654347375486540185600 : Int) * 1 * 4588886786605902729524601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2)) = N3.frac (4585654347375486540185600) (4588886786605902729524601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20003119578331705976286548175461733787885247986034337987049391363390530910348465299133337283700416991039312529416452204539295124313773277614678634838330214238651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4588886786605902729524601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19989029261559360965970225280053750050542363381300947511069254147416501869883001895331562742442486462495054263770215166105135835454990634829825262016104339865600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4585654347375486540185600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501 : Int) * 4588886786605902729524601 * (19989029261559360965970225280053750050542363381300947511069254147416501869883001895331562742442486462495054263770215166105135835454990634829825262016104339865600 : Int) = (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501 : Int) * 20003119578331705976286548175461733787885247986034337987049391363390530910348465299133337283700416991039312529416452204539295124313773277614678634838330214238651 * (4585654347375486540185600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))) = N3.frac (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501) (19989029261559360965970225280053750050542363381300947511069254147416501869883001895331562742442486462495054263770215166105135835454990634829825262016104339865600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19989029261559360965970225280053750050542363381300947511069254147416501869883001895331562742442486462495054263770215166105135835454990634829825262016104339865600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501 : Int) * (9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800 : Int) = (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501 : Int) * 1 * 19989029261559360965970225280053750050542363381300947511069254147416501869883001895331562742442486462495054263770215166105135835454990634829825262016104339865600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2)))) = N3.frac (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501) (9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G020082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G020082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G020082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((260664270819 : Int) * 1099511627776 - (1042657083275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G020082F01LogUp - q11EdgeS002G020082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1042657083275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1042657083275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1042657083275 : Int) = (1 : Int) * 1099511627776 * (1042657083275 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082F01LogUp - q11EdgeS002G020082F01LogDown) / q11EdgeS002G020082F01LogDown) = N3.frac (1) (1042657083275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29701157552787788683792681321454006870354508549627420587940799255617144559798285895095263165133647480051036762646278529830906543983656808 : Int) * 9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800 - (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501 : Int) * 559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545) * (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) = (-40859772676207677015600382195738698260283310833837532683941419997619407070524564651374338756383109216901975973582055984903264533857307549896699312084979337614017 : Int) * 559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 * 9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) = N3.frac (-40859772676207677015600382195738698260283310833837532683941419997619407070524564651374338756383109216901975973582055984903264533857307549896699312084979337614017) (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40859772676207677015600382195738698260283310833837532683941419997619407070524564651374338756383109216901975973582055984903264533857307549896699312084979337614017 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600) * (14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 : Int) = (39918183815764051135146015441840222626358486667060622370616904492846391997143461865696770220010030442842796541088081652632761903375304558482916927095709824635446997985343698691 : Int) * 769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) + ((q11EdgeS002G020082F01LogK : Rat) * L2.lo)) = N3.frac (39918183815764051135146015441840222626358486667060622370616904492846391997143461865696770220010030442842796541088081652632761903375304558482916927095709824635446997985343698691) (14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29701157552787788683792681321454006870354508549627420587940799255617144559798285895095263165133647480051036762646278529830906543983656808 : Int) * 9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800 + (64855587539059123385355989957129698051216478731382057473769096737562569519458140734090095946006173232218277476488231620885412850661818578501 : Int) * 559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545) * (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) = (-40859772676207677005612621714723593258938488380439559184054082272986570219564123753789703050386555543852101197897105307141649802478119880280345733083059276524863 : Int) * 559409532622455325679375638545392885052196813865976041495997616394417123993451264610334588975459810916228872383726409752002481576900786545 * 9994514630779680482985112640026875025271181690650473755534627073708250934941500947665781371221243231247527131885107583052567917727495317414912631008052169932800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) = N3.frac (-40859772676207677005612621714723593258938488380439559184054082272986570219564123753789703050386555543852101197897105307141649802478119880280345733083059276524863) (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1042657083275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40859772676207677005612621714723593258938488380439559184054082272986570219564123753789703050386555543852101197897105307141649802478119880280345733083059276524863 : Int) * 1042657083275 + (1 : Int) * 769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600) * (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) = (-40859772675469584262644069039698508633248403172548531451007882027120632705895113838540781419767553920320416732914818929401649804783242349487294170920642073636159 : Int) * 769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 * 1042657083275 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) + ((q11EdgeS002G020082F01LogUp - q11EdgeS002G020082F01LogDown) / q11EdgeS002G020082F01LogDown)) = N3.frac (-40859772675469584262644069039698508633248403172548531451007882027120632705895113838540781419767553920320416732914818929401649804783242349487294170920642073636159) (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-40859772675469584262644069039698508633248403172548531451007882027120632705895113838540781419767553920320416732914818929401649804783242349487294170920642073636159 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600) * (14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 : Int) = (39918183815778129137237129937352619080517161333549599397379238590350418796943078029933519842823780473140316604545635134130065924937779349742484112685011998664638035933007579389 : Int) * 769577626570035397189853673282069376945880990180086479176166284675535321990495572970265165584035728806059589155153283895047729665017139440948272587620017084825600 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) + ((q11EdgeS002G020082F01LogUp - q11EdgeS002G020082F01LogDown) / q11EdgeS002G020082F01LogDown)) + ((q11EdgeS002G020082F01LogK : Rat) * L2.hi)) = N3.frac (39918183815778129137237129937352619080517161333549599397379238590350418796943078029933519842823780473140316604545635134130065924937779349742484112685011998664638035933007579389) (14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2990116328560 : Int) * 14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 ≤ (39918183815764051135146015441840222626358486667060622370616904492846391997143461865696770220010030442842796541088081652632761903375304558482916927095709824635446997985343698691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12511185438799673967513822511302970775941469000854433252611056736459061286182195710974409980077807922918539891225469604629377863552008816955833389907675824237842738565890441216 rfl
  have hInt115 : (39918183815764051135146015441840222626358486667060622370616904492846391997143461865696770220010030442842796541088081652632761903375304558482916927095709824635446997985343698691 : Int) * 1099511627776 < ((2990116328560 : Int)+1) * 14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2167342900014782918584155571011890081943529133378783589585718407651338379469041261267280952845236831225357912179401075131511755608016578264890193077630287762157261434109558783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) + ((q11EdgeS002G020082F01LogK : Rat) * L2.lo))) = N3.frac (2990116328560) 1099511627776 := root129_rdn_cert (2990116328560 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2990116328562 : Int)-1) * 14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 < (39918183815778129137237129937352619080517161333549599397379238590350418796943078029933519842823780473140316604545635134130065924937779349742484112685011998664638035933007579389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13311584095020447908239916927643057060165520323143895042214686954752700980480893158033040134350365717008085211497241428576148861164516982263832985693840386544742501344937508863 rfl
  have hInt119 : (39918183815778129137237129937352619080517161333549599397379238590350418796943078029933519842823780473140316604545635134130065924937779349742484112685011998664638035933007579389 : Int) * 1099511627776 ≤ (2990116328562 : Int) * 14678528338814456886097978082314860857884998134233216842196775144110399665651236972241690932923044754143897803404870679760889619160025395220723582985306112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1366944243794008977858061154671803797719477811089321799982088189357698685170343814208650798572679037135812591907629251184740757995508412956890597291465725455257498655062491136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) + ((q11EdgeS002G020082F01LogUp - q11EdgeS002G020082F01LogDown) / q11EdgeS002G020082F01LogDown)) + ((q11EdgeS002G020082F01LogK : Rat) * L2.hi))) = N3.frac (2990116328562) 1099511627776 := root129_rup_cert (2990116328562 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082F01LogPositive.lo = N3.frac (186882270535) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G020082F01LogPositive.hi = N3.frac (1495058164281) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2990116328560 : Int) * 68719476736 = (186882270535 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) + ((q11EdgeS002G020082F01LogK : Rat) * L2.lo))) = q11EdgeS002G020082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2990116328562 : Int) * 549755813888 = (1495058164281 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082F01LogY * q11EdgeS002G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082F01LogY) * q11EdgeS002G020082F01LogP6) / ((1 : Rat) - (q11EdgeS002G020082F01LogY ^ 2))))) + ((q11EdgeS002G020082F01LogUp - q11EdgeS002G020082F01LogDown) / q11EdgeS002G020082F01LogDown)) + ((q11EdgeS002G020082F01LogK : Rat) * L2.hi))) = q11EdgeS002G020082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082F01LogValue : QI := ⟨((186882270535 : Rat) / 68719476736), ((1495058164281 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082F01LogValue_exact : logI q11EdgeS002G020082F01LogArgument = q11EdgeS002G020082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082F01LogArgument q11EdgeS002G020082F01LogK q11EdgeS002G020082F01LogPositive q11EdgeS002G020082F01LogValue q11EdgeS002G020082F01LogK_exact q11EdgeS002G020082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F01LogArgument = N3.frac (23990964544371267880747568500355730051266921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (23990964544371267880747568500355730051266921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23990964544371267880747568500355730051266920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F01LogPositive.lo = N3.frac (186882270535) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G020082F01LogPositive.hi = N3.frac (1495058164281) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G020082F01LogValue.lo = N3.frac (186882270535) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G020082F01LogValue.hi = N3.frac (1495058164281) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186882270535 : Int) * 68719476736 = (186882270535 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G020082F01LogPositive.lo = q11EdgeS002G020082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495058164281 : Int) * 549755813888 = (1495058164281 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G020082F01LogPositive.hi = q11EdgeS002G020082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082F01AtanMagnitude : Rat := ((4893065007522723015661 : Rat) / 221086807675000000000)
def q11EdgeS002G020082F01AtanReduced : Rat := ((221086807675000000000 : Rat) / 4893065007522723015661)
def q11EdgeS002G020082F01AtanRatio : Rat := ((221086807675000000000 : Rat) / 4893065007522723015661)
def q11EdgeS002G020082F01AtanDown : Rat := ((12420002361 : Rat) / 274877906944)
def q11EdgeS002G020082F01AtanUp : Rat := ((49680009445 : Rat) / 1099511627776)
def q11EdgeS002G020082F01AtanIndex : Nat := 0
theorem q11EdgeS002G020082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082F01AtanArgument = q11EdgeS002G020082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082F01AtanArgument = N3.frac (4893065007522723015661) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (4893065007522723015661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4893065007522723015661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082F01AtanMagnitude = N3.frac (4893065007522723015661) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4893065007522723015661 : Int) * 221086807675000000000 = (4893065007522723015661 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082F01AtanArgument = q11EdgeS002G020082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082F01AtanMagnitude = q11EdgeS002G020082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G020082F01AtanMagnitude = N3.frac (4893065007522723015661) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (4893065007522723015661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4671978199847723015660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (4893065007522723015661 : Int) = (221086807675000000000 : Int) * 1 * (4893065007522723015661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082F01AtanMagnitude) = N3.frac (221086807675000000000) (4893065007522723015661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082F01AtanReduced = N3.frac (221086807675000000000) (4893065007522723015661) := rfl
  have hInt14 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 4893065007522723015661 = (221086807675000000000 : Int) * 4893065007522723015661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082F01AtanMagnitude) = q11EdgeS002G020082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082F01AtanIndex_exact : atIdx q11EdgeS002G020082F01AtanReduced = q11EdgeS002G020082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G020082F01AtanReduced = N3.frac (221086807675000000000) (4893065007522723015661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4893065007522723015661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4893065007522723015660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 4893065007522723015661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3124370546122723015660 rfl
  have hBridge13 : q11EdgeS002G020082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082F01AtanIndex]
theorem q11EdgeS002G020082F01AtanRatio_exact : (q11EdgeS002G020082F01AtanReduced - (q11EdgeS002G020082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082F01AtanReduced * ((q11EdgeS002G020082F01AtanIndex : Rat) / 4)) = q11EdgeS002G020082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G020082F01AtanReduced = N3.frac (221086807675000000000) (4893065007522723015661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 4893065007522723015661) * (4893065007522723015661 : Int) = (221086807675000000000 : Int) * 4893065007522723015661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082F01AtanReduced - ((q11EdgeS002G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (4893065007522723015661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4893065007522723015661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082F01AtanReduced * ((q11EdgeS002G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082F01AtanReduced * ((q11EdgeS002G020082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (4893065007522723015661 : Int) = (221086807675000000000 : Int) * 4893065007522723015661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F01AtanReduced - ((q11EdgeS002G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F01AtanReduced * ((q11EdgeS002G020082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (4893065007522723015661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082F01AtanRatio = N3.frac (221086807675000000000) (4893065007522723015661) := rfl
  have hInt35 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4893065007522723015661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 4893065007522723015661 = (221086807675000000000 : Int) * 4893065007522723015661 := rfl
  have hBridge38 : ((q11EdgeS002G020082F01AtanReduced - ((q11EdgeS002G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F01AtanReduced * ((q11EdgeS002G020082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082F01AtanDown_exact : rdn q11EdgeS002G020082F01AtanRatio = q11EdgeS002G020082F01AtanDown := by
  have hBridge1 : q11EdgeS002G020082F01AtanRatio = N3.frac (221086807675000000000) (4893065007522723015661) := rfl
  have hInt2 : 0 < (4893065007522723015661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49680009444 : Int) * 4893065007522723015661 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2703889518165360097516 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((49680009444 : Int)+1) * 4893065007522723015661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2189175489357362918144 rfl
  have hBridge5 : (rdn q11EdgeS002G020082F01AtanRatio) = N3.frac (49680009444) 1099511627776 := root129_rdn_cert (49680009444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49680009444 : Int) * 274877906944 = (12420002361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082F01AtanRatio) = q11EdgeS002G020082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082F01AtanUp_exact : rup q11EdgeS002G020082F01AtanRatio = q11EdgeS002G020082F01AtanUp := by
  have hBridge1 : q11EdgeS002G020082F01AtanRatio = N3.frac (221086807675000000000) (4893065007522723015661) := rfl
  have hInt2 : 0 < (4893065007522723015661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49680009445 : Int)-1) * 4893065007522723015661 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2703889518165360097515 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (49680009445 : Int) * 4893065007522723015661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2189175489357362918145 rfl
  have hBridge5 : (rup q11EdgeS002G020082F01AtanRatio) = N3.frac (49680009445) 1099511627776 := root129_rup_cert (49680009445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F01AtanUp = N3.frac (49680009445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49680009445 : Int) * 1099511627776 = (49680009445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082F01AtanRatio) = q11EdgeS002G020082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082F01AtanH0 : Rat := ((947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G020082F01AtanH1 : Rat := ((12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G020082F01AtanH2 : Rat := ((33166295397346501411126965174707585223998182425433119399422443112216237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G020082F01AtanH3 : Rat := ((62699347576329594894276870194857262049276049575 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G020082F01AtanH4 : Rat := ((829748192857232347441607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G020082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F01AtanP1 : Rat := ((154256458647245574321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G020082F01AtanP2 : Rat := ((23795055034389383920793263514121134611041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G020082F01AtanP3 : Rat := ((3670540922921218618156880581308157825145620817665382992678161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G020082F01AtanP4 : Rat := ((566204644089619564805412424347725602938557750563013451251897487310140054359103681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G020082F01AtanP5 : Rat := ((87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G020082F01AtanP6 : Rat := ((13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G020082F01AtanH6_exact : hsum (-q11EdgeS002G020082F01AtanDown ^ 2) 6 0 = q11EdgeS002G020082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge8 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (-154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082F01AtanH5_exact : hsum (-q11EdgeS002G020082F01AtanDown ^ 2) 5 1 = q11EdgeS002G020082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge8 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (-154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-154256458647245574321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH6)) = q11EdgeS002G020082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F01AtanDown ^ 2) 5 0 q11EdgeS002G020082F01AtanH6 q11EdgeS002G020082F01AtanH5 q11EdgeS002G020082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fef3284ee1533399 : q11EdgeS002G020082F01AtanH4 = N3.frac (829748192857232347441607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanH4_exact : hsum (-q11EdgeS002G020082F01AtanDown ^ 2) 4 2 = q11EdgeS002G020082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge8 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (-154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F01AtanH4 = N3.frac (829748192857232347441607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fef3284ee1533399
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-154256458647245574321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-154256458647245574321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH5) = N3.frac (-154256458647245574321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-154256458647245574321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829748192857232347441607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH5)) = N3.frac (829748192857232347441607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829748192857232347441607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829748192857232347441607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH5)) = q11EdgeS002G020082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F01AtanDown ^ 2) 4 1 q11EdgeS002G020082F01AtanH5 q11EdgeS002G020082F01AtanH4 q11EdgeS002G020082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1aa4cbc4692accc7 : q11EdgeS002G020082F01AtanH3 = N3.frac (62699347576329594894276870194857262049276049575) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanH3_exact : hsum (-q11EdgeS002G020082F01AtanDown ^ 2) 3 3 = q11EdgeS002G020082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge8 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (-154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F01AtanH3 = N3.frac (62699347576329594894276870194857262049276049575) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1aa4cbc4692accc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F01AtanH4 = N3.frac (829748192857232347441607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fef3284ee1533399
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-154256458647245574321 : Int) * (829748192857232347441607 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-14221557533234267469673208702931993080685983 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH4) = N3.frac (-14221557533234267469673208702931993080685983) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-14221557533234267469673208702931993080685983 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62699347576329594894276870194857262049276049575 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH4)) = N3.frac (62699347576329594894276870194857262049276049575) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62699347576329594894276870194857262049276049575 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62699347576329594894276870194857262049276049575 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH4)) = q11EdgeS002G020082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F01AtanDown ^ 2) 3 2 q11EdgeS002G020082F01AtanH4 q11EdgeS002G020082F01AtanH3 q11EdgeS002G020082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d637069f5375d4b9 : q11EdgeS002G020082F01AtanH2 = N3.frac (33166295397346501411126965174707585223998182425433119399422443112216237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanH2_exact : hsum (-q11EdgeS002G020082F01AtanDown ^ 2) 2 4 = q11EdgeS002G020082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge8 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (-154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F01AtanH2 = N3.frac (33166295397346501411126965174707585223998182425433119399422443112216237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d637069f5375d4b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F01AtanH3 = N3.frac (62699347576329594894276870194857262049276049575) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1aa4cbc4692accc7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-154256458647245574321 : Int) * (62699347576329594894276870194857262049276049575 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-9671779316617363180559482500119953184555900627373179459440942963575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH3) = N3.frac (-9671779316617363180559482500119953184555900627373179459440942963575) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-9671779316617363180559482500119953184555900627373179459440942963575 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33166295397346501411126965174707585223998182425433119399422443112216237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH3)) = N3.frac (33166295397346501411126965174707585223998182425433119399422443112216237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33166295397346501411126965174707585223998182425433119399422443112216237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33166295397346501411126965174707585223998182425433119399422443112216237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH3)) = q11EdgeS002G020082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F01AtanDown ^ 2) 2 3 q11EdgeS002G020082F01AtanH3 q11EdgeS002G020082F01AtanH2 q11EdgeS002G020082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d2261e7f6664264 : q11EdgeS002G020082F01AtanH1 = N3.frac (12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanH1_exact : hsum (-q11EdgeS002G020082F01AtanDown ^ 2) 1 5 = q11EdgeS002G020082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge8 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (-154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F01AtanH1 = N3.frac (12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1d2261e7f6664264
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F01AtanH2 = N3.frac (33166295397346501411126965174707585223998182425433119399422443112216237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d637069f5375d4b9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-154256458647245574321 : Int) * (33166295397346501411126965174707585223998182425433119399422443112216237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-5116115274443111818927922641424652796740473320926919130255581443050719037571894968206450077 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH2) = N3.frac (-5116115274443111818927922641424652796740473320926919130255581443050719037571894968206450077) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-5116115274443111818927922641424652796740473320926919130255581443050719037571894968206450077 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH2)) = N3.frac (12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH2)) = q11EdgeS002G020082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F01AtanDown ^ 2) 1 4 q11EdgeS002G020082F01AtanH2 q11EdgeS002G020082F01AtanH1 q11EdgeS002G020082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_41e6850646ddf8c9 : q11EdgeS002G020082F01AtanH0 = N3.frac (947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanH0_exact : hsum (-q11EdgeS002G020082F01AtanDown ^ 2) 0 6 = q11EdgeS002G020082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge8 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (-154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F01AtanH0 = N3.frac (947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_41e6850646ddf8c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F01AtanH1 = N3.frac (12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1d2261e7f6664264
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-154256458647245574321 : Int) * (12532793268397104955956841672677495513686823885019386546527858423693836649429438425185108485929 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-644421435513658574936731764535342410924543950447006357196664317430333010613822649608689346619530570731268784076403 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH1) = N3.frac (-644421435513658574936731764535342410924543950447006357196664317430333010613822649608689346619530570731268784076403) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-644421435513658574936731764535342410924543950447006357196664317430333010613822649608689346619530570731268784076403 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH1)) = N3.frac (947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F01AtanDown ^ 2)) * q11EdgeS002G020082F01AtanH1)) = q11EdgeS002G020082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F01AtanDown ^ 2) 0 5 q11EdgeS002G020082F01AtanH1 q11EdgeS002G020082F01AtanH0 q11EdgeS002G020082F01AtanH1_exact hBridge33
theorem q11EdgeS002G020082F01AtanP0_exact : (q11EdgeS002G020082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ef54d441b9c624d2 : q11EdgeS002G020082F01AtanP1 = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanP1_exact : (q11EdgeS002G020082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G020082F01AtanP1 = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ef54d441b9c624d2
  have hBridge2 : q11EdgeS002G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge10 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (154256458647245574321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F01AtanP0 * (q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154256458647245574321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (154256458647245574321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F01AtanP0 * (q11EdgeS002G020082F01AtanDown ^ 2)) = q11EdgeS002G020082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01AtanDown ^ 2) 0 q11EdgeS002G020082F01AtanP0 q11EdgeS002G020082F01AtanP1 q11EdgeS002G020082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_50e4c3aceebea62e : q11EdgeS002G020082F01AtanP2 = N3.frac (23795055034389383920793263514121134611041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanP2_exact : (q11EdgeS002G020082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G020082F01AtanP2 = N3.frac (23795055034389383920793263514121134611041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_50e4c3aceebea62e
  have hBridge2 : q11EdgeS002G020082F01AtanP1 = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ef54d441b9c624d2
  have hBridge3 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge10 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154256458647245574321 : Int) * (154256458647245574321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (23795055034389383920793263514121134611041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F01AtanP1 * (q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (23795055034389383920793263514121134611041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23795055034389383920793263514121134611041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (23795055034389383920793263514121134611041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F01AtanP1 * (q11EdgeS002G020082F01AtanDown ^ 2)) = q11EdgeS002G020082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01AtanDown ^ 2) 1 q11EdgeS002G020082F01AtanP1 q11EdgeS002G020082F01AtanP2 q11EdgeS002G020082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b23a899e1fa42c5 : q11EdgeS002G020082F01AtanP3 = N3.frac (3670540922921218618156880581308157825145620817665382992678161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanP3_exact : (q11EdgeS002G020082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G020082F01AtanP3 = N3.frac (3670540922921218618156880581308157825145620817665382992678161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1b23a899e1fa42c5
  have hBridge2 : q11EdgeS002G020082F01AtanP2 = N3.frac (23795055034389383920793263514121134611041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_50e4c3aceebea62e
  have hBridge3 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge10 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23795055034389383920793263514121134611041 : Int) * (154256458647245574321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3670540922921218618156880581308157825145620817665382992678161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F01AtanP2 * (q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (3670540922921218618156880581308157825145620817665382992678161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3670540922921218618156880581308157825145620817665382992678161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3670540922921218618156880581308157825145620817665382992678161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F01AtanP2 * (q11EdgeS002G020082F01AtanDown ^ 2)) = q11EdgeS002G020082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01AtanDown ^ 2) 2 q11EdgeS002G020082F01AtanP2 q11EdgeS002G020082F01AtanP3 q11EdgeS002G020082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_239d290e9cf89a77 : q11EdgeS002G020082F01AtanP4 = N3.frac (566204644089619564805412424347725602938557750563013451251897487310140054359103681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanP4_exact : (q11EdgeS002G020082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G020082F01AtanP4 = N3.frac (566204644089619564805412424347725602938557750563013451251897487310140054359103681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_239d290e9cf89a77
  have hBridge2 : q11EdgeS002G020082F01AtanP3 = N3.frac (3670540922921218618156880581308157825145620817665382992678161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1b23a899e1fa42c5
  have hBridge3 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge10 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3670540922921218618156880581308157825145620817665382992678161 : Int) * (154256458647245574321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (566204644089619564805412424347725602938557750563013451251897487310140054359103681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F01AtanP3 * (q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (566204644089619564805412424347725602938557750563013451251897487310140054359103681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566204644089619564805412424347725602938557750563013451251897487310140054359103681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (566204644089619564805412424347725602938557750563013451251897487310140054359103681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F01AtanP3 * (q11EdgeS002G020082F01AtanDown ^ 2)) = q11EdgeS002G020082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01AtanDown ^ 2) 3 q11EdgeS002G020082F01AtanP3 q11EdgeS002G020082F01AtanP4 q11EdgeS002G020082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_edc053f35b89e6f3 : q11EdgeS002G020082F01AtanP5 = N3.frac (87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanP5_exact : (q11EdgeS002G020082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G020082F01AtanP5 = N3.frac (87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_edc053f35b89e6f3
  have hBridge2 : q11EdgeS002G020082F01AtanP4 = N3.frac (566204644089619564805412424347725602938557750563013451251897487310140054359103681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_239d290e9cf89a77
  have hBridge3 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge10 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (566204644089619564805412424347725602938557750563013451251897487310140054359103681 : Int) * (154256458647245574321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F01AtanP4 * (q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F01AtanP4 * (q11EdgeS002G020082F01AtanDown ^ 2)) = q11EdgeS002G020082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01AtanDown ^ 2) 4 q11EdgeS002G020082F01AtanP4 q11EdgeS002G020082F01AtanP5 q11EdgeS002G020082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_354285a4abb202ea : q11EdgeS002G020082F01AtanP6 = N3.frac (13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanP6_exact : (q11EdgeS002G020082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G020082F01AtanP6 = N3.frac (13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_354285a4abb202ea
  have hBridge2 : q11EdgeS002G020082F01AtanP5 = N3.frac (87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_edc053f35b89e6f3
  have hBridge3 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12420002361 : Int) * (12420002361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154256458647245574321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F01AtanDown ^ 2) = (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanDown) := pow_two q11EdgeS002G020082F01AtanDown
  have hBridge10 : (q11EdgeS002G020082F01AtanDown ^ 2) = N3.frac (154256458647245574321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87340723266888798681387593225950355071428931914380777335056874527544877884431202816426119583630175601 : Int) * (154256458647245574321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F01AtanP5 * (q11EdgeS002G020082F01AtanDown ^ 2)) = N3.frac (13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F01AtanP5 * (q11EdgeS002G020082F01AtanDown ^ 2)) = q11EdgeS002G020082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F01AtanDown ^ 2) 5 q11EdgeS002G020082F01AtanP5 q11EdgeS002G020082F01AtanP6 q11EdgeS002G020082F01AtanP5_exact hBridge19
def q11EdgeS002G020082F01AtanSeries : QI := ⟨((889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Rat) / (385 * 2 ^ 494)), ((889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS002G020082F01AtanShifted : QI := ⟨((889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Rat) / (385 * 2 ^ 494)), ((889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS002G020082F01AtanPositive : QI := ⟨((573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039 : Rat) / (7343292236328125 * 2 ^ 494)), ((573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473 : Rat) / (7343292236328125 * 2 ^ 494))⟩
def q11EdgeS002G020082F01AtanValue : QI := ⟨((419365645935 : Rat) / 274877906944), ((838731291871 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_968d61e8e3e506c5 : q11EdgeS002G020082F01AtanSeries.lo = N3.frac (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7542f30febb07cb4 : q11EdgeS002G020082F01AtanSeries.hi = N3.frac (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanSeries_exact : atser q11EdgeS002G020082F01AtanRatio = q11EdgeS002G020082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082F01AtanRatio q11EdgeS002G020082F01AtanDown q11EdgeS002G020082F01AtanUp q11EdgeS002G020082F01AtanH0 q11EdgeS002G020082F01AtanP6 q11EdgeS002G020082F01AtanSeries
    q11EdgeS002G020082F01AtanDown_exact q11EdgeS002G020082F01AtanUp_exact q11EdgeS002G020082F01AtanH0_exact q11EdgeS002G020082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F01AtanDown = N3.frac (12420002361) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G020082F01AtanUp = N3.frac (49680009445) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082F01AtanH0 = N3.frac (947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_41e6850646ddf8c9
  have hBridge7 : q11EdgeS002G020082F01AtanP6 = N3.frac (13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_354285a4abb202ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (12420002361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12420002361 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (12420002361 : Int) * (947466352665228497470527670645170364773806682245127804090309145722232347116037807687547092411548752036178217232681357 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (11767534337070196581188436197328846323737910224442064107548385047090018801371761112444598838050120683955937015446673340300683877 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanH0) = N3.frac (11767534337070196581188436197328846323737910224442064107548385047090018801371761112444598838050120683955937015446673340300683877) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12420002361 : Int) * (13472870666839351356954888521556355727895130725076431990051544918480802899274910711552002756985782172700419654935326341921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (167333085491592388261088269208221737535013397165852927221896116399229124542170036225540064216041923828370921859987558468964313275481 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanP6) = N3.frac (167333085491592388261088269208221737535013397165852927221896116399229124542170036225540064216041923828370921859987558468964313275481) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (167333085491592388261088269208221737535013397165852927221896116399229124542170036225540064216041923828370921859987558468964313275481 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (12871775807045568327776020708324749041154876705065609786299701261479163426320772017349235708926301832951609373845196805304947175037 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanP6) / (13 : Rat)) = N3.frac (12871775807045568327776020708324749041154876705065609786299701261479163426320772017349235708926301832951609373845196805304947175037) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((11767534337070196581188436197328846323737910224442064107548385047090018801371761112444598838050120683955937015446673340300683877 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (12871775807045568327776020708324749041154876705065609786299701261479163426320772017349235708926301832951609373845196805304947175037 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanH0) - ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanP6) / (13 : Rat))) = N3.frac (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((11767534337070196581188436197328846323737910224442064107548385047090018801371761112444598838050120683955937015446673340300683877 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (12871775807045568327776020708324749041154876705065609786299701261479163426320772017349235708926301832951609373845196805304947175037 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (889129755830367466225900751707129854536470922820588374876837433894870059969930757224470072818549738606584109933521197127729097447852051212142370859517 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanH0) + ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanP6) / (13 : Rat))) = N3.frac (889129755830367466225900751707129854536470922820588374876837433894870059969930757224470072818549738606584109933521197127729097447852051212142370859517) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49680009445 : Int) * 274877906944 - (12420002361 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G020082F01AtanUp - q11EdgeS002G020082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((889129755830367466225900751707129854536470922820588374876837433894870059969930757224470072818549738606584109933521197127729097447852051212142370859517 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanH0) + ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F01AtanUp - q11EdgeS002G020082F01AtanDown)) = N3.frac (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082F01AtanSeries.lo = N3.frac (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_968d61e8e3e506c5
  have hBridge52 : q11EdgeS002G020082F01AtanSeries.hi = N3.frac (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7542f30febb07cb4
  have hInt53 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanH0) - ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanP6) / (13 : Rat))) = q11EdgeS002G020082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanH0) + ((q11EdgeS002G020082F01AtanDown * q11EdgeS002G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F01AtanUp - q11EdgeS002G020082F01AtanDown)) = q11EdgeS002G020082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4cc2688a064519c : q11EdgeS002G020082F01AtanShifted.lo = N3.frac (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c3343914dbc59ec : q11EdgeS002G020082F01AtanShifted.hi = N3.frac (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanShifted_exact : atanS q11EdgeS002G020082F01AtanReduced = q11EdgeS002G020082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082F01AtanReduced q11EdgeS002G020082F01AtanRatio q11EdgeS002G020082F01AtanIndex q11EdgeS002G020082F01AtanSeries q11EdgeS002G020082F01AtanShifted
    q11EdgeS002G020082F01AtanIndex_exact q11EdgeS002G020082F01AtanRatio_exact q11EdgeS002G020082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F01AtanSeries.lo = N3.frac (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_968d61e8e3e506c5
  have hBridge5 : q11EdgeS002G020082F01AtanSeries.hi = N3.frac (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7542f30febb07cb4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082F01AtanSeries.lo) = N3.frac (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082F01AtanSeries.hi) = N3.frac (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082F01AtanShifted.lo = N3.frac (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4cc2688a064519c
  have hBridge17 : q11EdgeS002G020082F01AtanShifted.hi = N3.frac (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8c3343914dbc59ec
  have hInt18 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082F01AtanSeries.lo) = q11EdgeS002G020082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082F01AtanSeries.hi) = q11EdgeS002G020082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_85f0246c76a2b6f0 : q11EdgeS002G020082F01AtanPositive.lo = N3.frac (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1d6f8f35b52cb04 : q11EdgeS002G020082F01AtanPositive.hi = N3.frac (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F01AtanPositive_exact : atanP q11EdgeS002G020082F01AtanMagnitude = q11EdgeS002G020082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082F01AtanMagnitude q11EdgeS002G020082F01AtanReduced q11EdgeS002G020082F01AtanShifted q11EdgeS002G020082F01AtanPositive
    q11EdgeS002G020082F01AtanReduced_exact q11EdgeS002G020082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F01AtanMagnitude = N3.frac (4893065007522723015661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (4893065007522723015661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4671978199847723015660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082F01AtanShifted.lo = N3.frac (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4cc2688a064519c
  have hBridge24 : q11EdgeS002G020082F01AtanShifted.hi = N3.frac (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8c3343914dbc59ec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (889129755848276772392544505490265193162831354547062098004172950900205978477741709283584197649307086096171244188938385660107496072134343796271435983357 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039 : Int) * 100000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F01AtanShifted.hi) = N3.frac (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (889129755830367456314633380282042242148934977410531613187582370994350524519160785885514234551555285247672614060268785754989879587050511127333046081027 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473 : Int) * 200000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F01AtanShifted.lo) = N3.frac (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082F01AtanPositive.lo = N3.frac (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85f0246c76a2b6f0
  have hBridge46 : q11EdgeS002G020082F01AtanPositive.hi = N3.frac (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1d6f8f35b52cb04
  have hInt47 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F01AtanShifted.hi) = q11EdgeS002G020082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F01AtanShifted.lo) = q11EdgeS002G020082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082F01AtanValue_exact : atanI q11EdgeS002G020082F01AtanArgument = q11EdgeS002G020082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082F01AtanArgument q11EdgeS002G020082F01AtanMagnitude q11EdgeS002G020082F01AtanPositive q11EdgeS002G020082F01AtanValue
    q11EdgeS002G020082F01AtanMagnitude_exact q11EdgeS002G020082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F01AtanArgument = N3.frac (4893065007522723015661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (4893065007522723015661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4893065007522723015661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F01AtanPositive.lo = N3.frac (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85f0246c76a2b6f0
  have hBridge10 : q11EdgeS002G020082F01AtanPositive.hi = N3.frac (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1d6f8f35b52cb04
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1677462583740 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) ≤ (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 250502940660277742959882239339465877249602157074088150438428030713152853716541853248021651269066312351655194046958030775049555295820810362841981935823803233299595264 rfl
  have hInt13 : (573009319215791533207420388402956364508599926662421798576204634656216928018987908849783893846550716432186879621335992222870025940453850784170722368290210955761562039 : Int) * 1099511627776 < ((1677462583740 : Int)+1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125082431799615072378216177370024443910776056965291191149314290991774683610211197922702676755760065428511483603586203542059029278093561463071054864176196766700404735 rfl
  have hBridge14 : (rdn q11EdgeS002G020082F01AtanPositive.lo) = N3.frac (1677462583740) 1099511627776 := root129_rdn_cert (1677462583740 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1677462583742 : Int)-1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) < (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250503150579422069359695557611323556859216039607356823529160058979112785384032655212387404202034568205188732062850899087925121046679359094480358507574585180236546047 rfl
  have hInt17 : (573009319216133126304656422359223704085280812902168333220653044050423824077638079110768056891341673934448937657652094935156433983954905556161736900319824623973158473 : Int) * 1099511627776 ≤ (1677462583742 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 125082221880470745978402859098166764301162174432022518058582262725814751942720395958336923822791809574977945587693335229183463527235012731432678292425414819763453952 rfl
  have hBridge18 : (rup q11EdgeS002G020082F01AtanPositive.hi) = N3.frac (1677462583742) 1099511627776 := root129_rup_cert (1677462583742 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082F01AtanValue.lo = N3.frac (419365645935) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G020082F01AtanValue.hi = N3.frac (838731291871) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677462583740 : Int) * 274877906944 = (419365645935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082F01AtanPositive.lo) = q11EdgeS002G020082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677462583742 : Int) * 549755813888 = (838731291871 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082F01AtanPositive.hi) = q11EdgeS002G020082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082F01 : EV := ⟨⟨((917049400961 : Rat) / 549755813888), ((1834098801927 : Rat) / 1099511627776)⟩, ⟨((186882270535 : Rat) / 137438953472), ((1495058164281 : Rat) / 1099511627776)⟩, ⟨((419365645935 : Rat) / 274877906944), ((838731291871 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G020082F01AtU_exact : edge q11EdgeS002G020082F01U q11EdgeS002G020082Y = q11EdgeS002G020082F01 := by
  refine q11Edge082_exact q11EdgeS002G020082F01U q11EdgeS002G020082Y q11EdgeS002G020082F01LogArgument q11EdgeS002G020082F01AtanArgument q11EdgeS002G020082F01LogValue q11EdgeS002G020082F01AtanValue q11EdgeS002G020082F01
    q11EdgeS002G020082F01LogArgument_exact q11EdgeS002G020082F01AtanArgument_exact q11EdgeS002G020082F01LogValue_exact q11EdgeS002G020082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F01U = N3.frac (4893065007522723015661) (1257456665819175445000) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (1257456665819175445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257456665819175444999 rfl
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (4893065007522723015661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4893065007522723015661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082F01LogValue.lo = N3.frac (186882270535) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G020082F01LogValue.hi = N3.frac (1495058164281) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (186882270535 : Int) * (137438953472 : Int) = (186882270535 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.lo) = N3.frac (186882270535) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1495058164281 : Int) * (1099511627776 : Int) = (1495058164281 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.hi) = N3.frac (1495058164281) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082F01AtanValue.lo = N3.frac (419365645935) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G020082F01AtanValue.hi = N3.frac (838731291871) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((186882270535 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49443317063 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.lo) - (1 : Rat)) = N3.frac (49443317063) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172823528186577906750759895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4893065007522723015661 : Int) * (49443317063 : Int) * (172823528186577906750759895040000 : Int) = (241929364576816474240454337523643 : Int) * 1257456665819175445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.lo) - (1 : Rat))) = N3.frac (241929364576816474240454337523643) (172823528186577906750759895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1080147051166111917192249344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (419365645935 : Int) * (1080147051166111917192249344 : Int) = (289738162213542157972265625 : Int) * 251491333163835089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082F01AtanValue.lo) = N3.frac (289738162213542157972265625) (1080147051166111917192249344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172823528186577906750759895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1080147051166111917192249344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172823528186577906750759895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((241929364576816474240454337523643 : Int) * 1080147051166111917192249344 + (289738162213542157972265625 : Int) * 172823528186577906750759895040000) * (172823528186577906750759895040000 : Int) = (288287470530983219516016837523643 : Int) * 172823528186577906750759895040000 * 1080147051166111917192249344 := rfl
  have hBridge57 : ((q11EdgeS002G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F01AtanValue.lo)) = N3.frac (288287470530983219516016837523643) (172823528186577906750759895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1495058164281 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395546536505 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.hi) - (1 : Rat)) = N3.frac (395546536505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (276517645098524650801215832064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4893065007522723015661 : Int) * (395546536505 : Int) * (276517645098524650801215832064000 : Int) = (387086983323884971786231484640961 : Int) * 1257456665819175445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.hi) - (1 : Rat))) = N3.frac (387086983323884971786231484640961) (276517645098524650801215832064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (838731291871 : Int) * (2160294102332223834384498688 : Int) = (579476324427775212218515625 : Int) * 251491333163835089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082F01AtanValue.hi) = N3.frac (579476324427775212218515625) (2160294102332223834384498688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (276517645098524650801215832064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (276517645098524650801215832064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((387086983323884971786231484640961 : Int) * 2160294102332223834384498688 + (579476324427775212218515625 : Int) * 276517645098524650801215832064000) * (276517645098524650801215832064000 : Int) = (461259952850640198950201484640961 : Int) * 276517645098524650801215832064000 * 2160294102332223834384498688 := rfl
  have hBridge77 : ((q11EdgeS002G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F01AtanValue.hi)) = N3.frac (461259952850640198950201484640961) (276517645098524650801215832064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172823528186577906750759895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1834098801922 : Int) * 172823528186577906750759895040000 ≤ (288287470530983219516016837523643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11454679113444573493961548627968 rfl
  have hInt80 : (288287470530983219516016837523643 : Int) * 1099511627776 < ((1834098801922 : Int)+1) * 172823528186577906750759895040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161368849073133333256798346412031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F01AtanValue.lo))) = N3.frac (1834098801922) 1099511627776 := root129_rdn_cert (1834098801922 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (276517645098524650801215832064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1834098801927 : Int)-1) * 276517645098524650801215832064000 < (461259952850640198950201484640961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85488286749047168029276279668735 rfl
  have hInt84 : (461259952850640198950201484640961 : Int) * 1099511627776 ≤ (1834098801927 : Int) * 276517645098524650801215832064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191029358349477482771939552395264 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F01AtanValue.hi))) = N3.frac (1834098801927) 1099511627776 := root129_rup_cert (1834098801927 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082F01.g.lo = N3.frac (917049400961) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1834098801922 : Int) * 549755813888 = (917049400961 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F01AtanValue.lo))) = q11EdgeS002G020082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082F01.g.hi = N3.frac (1834098801927) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1834098801927 : Int) * 1099511627776 = (1834098801927 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F01AtanValue.hi))) = q11EdgeS002G020082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082F01.l.lo = N3.frac (186882270535) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186882270535 : Int) * 137438953472 = (186882270535 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.lo) = q11EdgeS002G020082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082F01.l.hi = N3.frac (1495058164281) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1495058164281 : Int) * 1099511627776 = (1495058164281 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F01LogValue.hi) = q11EdgeS002G020082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082F01.a.lo = N3.frac (419365645935) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419365645935 : Int) * 274877906944 = (419365645935 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G020082F01AtanValue.lo = q11EdgeS002G020082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082F01.a.hi = N3.frac (838731291871) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (838731291871 : Int) * 549755813888 = (838731291871 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G020082F01AtanValue.hi = q11EdgeS002G020082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082F01_exact : edge (q11EdgeS002G020082X + frequencyEdge 1) q11EdgeS002G020082Y = q11EdgeS002G020082F01 := by
  rw [q11EdgeS002G020082F01U_exact]
  exact q11EdgeS002G020082F01AtU_exact

end Li2Lean.P0.Q11Data
end
