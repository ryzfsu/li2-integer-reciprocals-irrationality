/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G028.Coordinates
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
def q11EdgeS000G028082P01U : Rat := ((5077872414827153071847 : Rat) / 2501194945112046702500)
def q11EdgeS000G028082P01LogArgument : Rat := ((25800454290417753209509289861581928343991409 : Rat) / 6255976153454054316806392188541123506250000)
def q11EdgeS000G028082P01AtanArgument : Rat := ((5077872414827153071847 : Rat) / 125164009025000000000)
theorem q11EdgeS000G028082P01U_exact : q11EdgeS000G028082X - pinnedEdge 1 = q11EdgeS000G028082P01U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (12 : Int) * 5002389890224093405000) * (2501194945112046702500 : Int) = (5077872414827153071847 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 1) = N3.frac (5077872414827153071847) (2501194945112046702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P01U = N3.frac (5077872414827153071847) (2501194945112046702500) := rfl
  have hInt9 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5077872414827153071847 : Int) * 2501194945112046702500 = (5077872414827153071847 : Int) * 2501194945112046702500 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 1) = q11EdgeS000G028082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P01LogArgument_exact : q11EdgeS000G028082P01U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P01LogArgument := by
  have hBridge1 : q11EdgeS000G028082P01U = N3.frac (5077872414827153071847) (2501194945112046702500) := rfl
  have hInt2 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5077872414827153071847 : Int) * (5077872414827153071847 : Int) * (6255976153454054316806392188541123506250000 : Int) = (25784788261262542928058664861581928343991409 : Int) * 2501194945112046702500 * 2501194945112046702500 := rfl
  have hBridge6 : (q11EdgeS000G028082P01U * q11EdgeS000G028082P01U) = N3.frac (25784788261262542928058664861581928343991409) (6255976153454054316806392188541123506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01U ^ 2) = (q11EdgeS000G028082P01U * q11EdgeS000G028082P01U) := pow_two q11EdgeS000G028082P01U
  have hBridge8 : (q11EdgeS000G028082P01U ^ 2) = N3.frac (25784788261262542928058664861581928343991409) (6255976153454054316806392188541123506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt10 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50065603610000000 : Int) * (50065603610000000 : Int) * (1000956184552648690689022750166579761 : Int) = (2506564664833645032100000000000000 : Int) * 1000477978044818681 * 1000477978044818681 := rfl
  have hBridge14 : (q11EdgeS000G028082Y * q11EdgeS000G028082Y) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G028082Y ^ 2) = (q11EdgeS000G028082Y * q11EdgeS000G028082Y) := pow_two q11EdgeS000G028082Y
  have hBridge16 : (q11EdgeS000G028082Y ^ 2) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := hBridge15.trans hBridge14
  have hInt17 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25784788261262542928058664861581928343991409 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 6255976153454054316806392188541123506250000) * (6255976153454054316806392188541123506250000 : Int) = (25800454290417753209509289861581928343991409 : Int) * 6255976153454054316806392188541123506250000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P01U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (25800454290417753209509289861581928343991409) (6255976153454054316806392188541123506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P01LogArgument = N3.frac (25800454290417753209509289861581928343991409) (6255976153454054316806392188541123506250000) := rfl
  have hInt23 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25800454290417753209509289861581928343991409 : Int) * 6255976153454054316806392188541123506250000 = (25800454290417753209509289861581928343991409 : Int) * 6255976153454054316806392188541123506250000 := rfl
  have hBridge26 : ((q11EdgeS000G028082P01U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P01AtanArgument_exact : q11EdgeS000G028082P01U / q11EdgeS000G028082Y = q11EdgeS000G028082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P01U = N3.frac (5077872414827153071847) (2501194945112046702500) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5077872414827153071847 : Int) * 1000477978044818681 * (125164009025000000000 : Int) = (5077872414827153071847 : Int) * 2501194945112046702500 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P01U / q11EdgeS000G028082Y) = N3.frac (5077872414827153071847) (125164009025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P01AtanArgument = N3.frac (5077872414827153071847) (125164009025000000000) := rfl
  have hInt10 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077872414827153071847 : Int) * 125164009025000000000 = (5077872414827153071847 : Int) * 125164009025000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P01U / q11EdgeS000G028082Y) = q11EdgeS000G028082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P01LogK : Int := 2
def q11EdgeS000G028082P01LogDown : Rat := ((141704002293 : Rat) / 137438953472)
def q11EdgeS000G028082P01LogUp : Rat := ((1133632018345 : Rat) / 1099511627776)
def q11EdgeS000G028082P01LogY : Rat := ((4265048821 : Rat) / 279142955765)
theorem q11EdgeS000G028082P01LogK_exact : logRed q11EdgeS000G028082P01LogArgument = q11EdgeS000G028082P01LogK := by
  have hBridge1 : q11EdgeS000G028082P01LogArgument = N3.frac (25800454290417753209509289861581928343991409) (6255976153454054316806392188541123506250000) := rfl
  have hInt2 : (6255976153454054316806392188541123506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37894604242083803994170313953267231789489 : Int) * 25800454290417753209509289861581928343991409 + (-156282246066674423811435066224211300895506 : Int) * 6255976153454054316806392188541123506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P01LogArgument.num = (25800454290417753209509289861581928343991409 : Int) ∧ q11EdgeS000G028082P01LogArgument.den = (6255976153454054316806392188541123506250000 : Nat) := N3.canonical hInt2 (37894604242083803994170313953267231789489) (-156282246066674423811435066224211300895506) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25800454290417753209509289861581928343991409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25800454290417753209509289861581928343991409 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25800454290417753209509289861581928343991409 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6255976153454054316806392188541123506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6255976153454054316806392188541123506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6255976153454054316806392188541123506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25800454290417753209509289861581928343991409 : Int) * 1 * (25023904613816217267225568754164494025000000 : Int) = (25800454290417753209509289861581928343991409 : Int) * 6255976153454054316806392188541123506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P01LogArgument / pow2z (2 : Int)) = N3.frac (25800454290417753209509289861581928343991409) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25800454290417753209509289861581928343991409 : Int) * 3 ≤ (4 : Int) * 25023904613816217267225568754164494025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22694255584011609440374405431912191068025773 rfl
  have hBridge42 : (q11EdgeS000G028082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt45 : (2 : Int) * 25023904613816217267225568754164494025000000 ≤ (25800454290417753209509289861581928343991409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27353553643620825094076732076416796981974227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G028082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25800454290417753209509289861581928343991409 : Int) - (Nat.log2 6255976153454054316806392188541123506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G028082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G028082P01LogDown_exact : rdn (q11EdgeS000G028082P01LogArgument / pow2z q11EdgeS000G028082P01LogK) = q11EdgeS000G028082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogArgument = N3.frac (25800454290417753209509289861581928343991409) (6255976153454054316806392188541123506250000) := rfl
  have hInt10 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25800454290417753209509289861581928343991409 : Int) * 1 * (25023904613816217267225568754164494025000000 : Int) = (25800454290417753209509289861581928343991409 : Int) * 6255976153454054316806392188541123506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P01LogArgument / pow2z q11EdgeS000G028082P01LogK) = N3.frac (25800454290417753209509289861581928343991409) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25023904613816217267225568754164494025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133632018344 : Int) * 25023904613816217267225568754164494025000000 ≤ (25800454290417753209509289861581928343991409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9294621512062149994922842944707783949776384 rfl
  have hInt18 : (25800454290417753209509289861581928343991409 : Int) * 1099511627776 < ((1133632018344 : Int)+1) * 25023904613816217267225568754164494025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15729283101754067272302725809456710075223615 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P01LogArgument / pow2z q11EdgeS000G028082P01LogK)) = N3.frac (1133632018344) 1099511627776 := root129_rdn_cert (1133632018344 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P01LogDown = N3.frac (141704002293) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133632018344 : Int) * 137438953472 = (141704002293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P01LogArgument / pow2z q11EdgeS000G028082P01LogK)) = q11EdgeS000G028082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P01LogUp_exact : rup (q11EdgeS000G028082P01LogArgument / pow2z q11EdgeS000G028082P01LogK) = q11EdgeS000G028082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogArgument = N3.frac (25800454290417753209509289861581928343991409) (6255976153454054316806392188541123506250000) := rfl
  have hInt10 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25800454290417753209509289861581928343991409 : Int) * 1 * (25023904613816217267225568754164494025000000 : Int) = (25800454290417753209509289861581928343991409 : Int) * 6255976153454054316806392188541123506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P01LogArgument / pow2z q11EdgeS000G028082P01LogK) = N3.frac (25800454290417753209509289861581928343991409) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25023904613816217267225568754164494025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133632018345 : Int)-1) * 25023904613816217267225568754164494025000000 < (25800454290417753209509289861581928343991409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9294621512062149994922842944707783949776383 rfl
  have hInt18 : (25800454290417753209509289861581928343991409 : Int) * 1099511627776 ≤ (1133632018345 : Int) * 25023904613816217267225568754164494025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15729283101754067272302725809456710075223616 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P01LogArgument / pow2z q11EdgeS000G028082P01LogK)) = N3.frac (1133632018345) 1099511627776 := root129_rup_cert (1133632018345 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P01LogUp = N3.frac (1133632018345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133632018345 : Int) * 1099511627776 = (1133632018345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P01LogArgument / pow2z q11EdgeS000G028082P01LogK)) = q11EdgeS000G028082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P01LogY_exact : logCoordinate q11EdgeS000G028082P01LogDown = q11EdgeS000G028082P01LogY := by
  have hBridge1 : q11EdgeS000G028082P01LogDown = N3.frac (141704002293) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141704002293 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (4265048821 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P01LogDown - (1 : Rat)) = N3.frac (4265048821) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141704002293 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (279142955765 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P01LogDown + (1 : Rat)) = N3.frac (279142955765) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4265048821 : Int) * 137438953472 * (279142955765 : Int) = (4265048821 : Int) * 137438953472 * (279142955765 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P01LogDown - (1 : Rat)) / (q11EdgeS000G028082P01LogDown + (1 : Rat))) = N3.frac (4265048821) (279142955765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P01LogDown = ((q11EdgeS000G028082P01LogDown - (1 : Rat)) / (q11EdgeS000G028082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P01LogDown = N3.frac (4265048821) (279142955765) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt23 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4265048821 : Int) * 279142955765 = (4265048821 : Int) * 279142955765 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P01LogDown = q11EdgeS000G028082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P01LogH0 : Rat := ((180984372493632921945355381620134888984043292497360109051786008335170444253931935485610555529026413853785189848125908 : Rat) / 180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375)
def q11EdgeS000G028082P01LogH1 : Rat := ((774271929848151121940403804052271330993438739971409538247467611424461764398324554182903781013 : Rat) / 2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375)
def q11EdgeS000G028082P01LogH2 : Rat := ((5962151505739932951882485659993669315519158423599249442480948816811168 : Rat) / 29805786502152363590463857158921327165682736070113388508664547664484375)
def q11EdgeS000G028082P01LogH3 : Rat := ((54654769181074862863176650428898629033047369373 : Rat) / 382513916973234773216530246337457637264115439375)
def q11EdgeS000G028082P01LogH4 : Rat := ((77935673005312530499804 : Rat) / 701287107778986720617025)
def q11EdgeS000G028082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P01LogP1 : Rat := ((18190641445513490041 : Rat) / 77920789753220746735225)
def q11EdgeS000G028082P01LogP2 : Rat := ((330899436199233114468082370512206181681 : Rat) / 6071649475765631320897305497419962496255800625)
def q11EdgeS000G028082P01LogP3 : Rat := ((6019272998422816734320349394829956956497288312276830138921 : Rat) / 473107722256386723658156462840021066121948191589101404899437264515625)
def q11EdgeS000G028082P01LogP4 : Rat := ((109494436876970346459717626708716126058311194589037036430141300492229579985761 : Rat) / 36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625)
def q11EdgeS000G028082P01LogP5 : Rat := ((1991774041507377453227375898563995114403241441625840241226386793927182048169474843672946195306201 : Rat) / 2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625)
def q11EdgeS000G028082P01LogP6 : Rat := ((36231647429542006708172811979272526345317157902799277813394861053339259322587162736130998698018134108519020159044241 : Rat) / 223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625)
theorem q11EdgeS000G028082P01LogH6_exact : hsum (q11EdgeS000G028082P01LogY ^ 2) 6 0 = q11EdgeS000G028082P01LogH6 := by
  have hBridge1 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt2 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge6 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge8 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P01LogH5_exact : hsum (q11EdgeS000G028082P01LogY ^ 2) 5 1 = q11EdgeS000G028082P01LogH5 := by
  have hBridge1 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt2 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge6 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge8 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18190641445513490041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77920789753220746735225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH6)) = q11EdgeS000G028082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 5 0 q11EdgeS000G028082P01LogH6 q11EdgeS000G028082P01LogH5 q11EdgeS000G028082P01LogH6_exact hBridge32
theorem q11EdgeS000G028082P01LogH4_exact : hsum (q11EdgeS000G028082P01LogY ^ 2) 4 2 = q11EdgeS000G028082P01LogH4 := by
  have hBridge1 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt2 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge6 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge8 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogH4 = N3.frac (77935673005312530499804) (701287107778986720617025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18190641445513490041 : Int) * (1 : Int) * (77920789753220746735225 : Int) = (1653694676864862731 : Int) * 77920789753220746735225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH5) = N3.frac (1653694676864862731) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (701287107778986720617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77920789753220746735225 + (1653694676864862731 : Int) * 9) * (701287107778986720617025 : Int) = (77935673005312530499804 : Int) * 9 * 77920789753220746735225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH5)) = N3.frac (77935673005312530499804) (701287107778986720617025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (701287107778986720617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (701287107778986720617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77935673005312530499804 : Int) * 701287107778986720617025 = (77935673005312530499804 : Int) * 701287107778986720617025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH5)) = q11EdgeS000G028082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 4 1 q11EdgeS000G028082P01LogH5 q11EdgeS000G028082P01LogH4 q11EdgeS000G028082P01LogH5_exact hBridge32
theorem q11EdgeS000G028082P01LogH3_exact : hsum (q11EdgeS000G028082P01LogY ^ 2) 3 3 = q11EdgeS000G028082P01LogH3 := by
  have hBridge1 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt2 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge6 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge8 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogH3 = N3.frac (54654769181074862863176650428898629033047369373) (382513916973234773216530246337457637264115439375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P01LogH4 = N3.frac (77935673005312530499804) (701287107778986720617025) := rfl
  have hInt19 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (701287107778986720617025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54644845281890681888075749476779662466302205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18190641445513490041 : Int) * (77935673005312530499804 : Int) * (54644845281890681888075749476779662466302205625 : Int) = (1417699883454425014414421731280938106451964 : Int) * 77920789753220746735225 * 701287107778986720617025 := rfl
  have hBridge23 : ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH4) = N3.frac (1417699883454425014414421731280938106451964) (54644845281890681888075749476779662466302205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54644845281890681888075749476779662466302205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382513916973234773216530246337457637264115439375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54644845281890681888075749476779662466302205625 + (1417699883454425014414421731280938106451964 : Int) * 7) * (382513916973234773216530246337457637264115439375 : Int) = (54654769181074862863176650428898629033047369373 : Int) * 7 * 54644845281890681888075749476779662466302205625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH4)) = N3.frac (54654769181074862863176650428898629033047369373) (382513916973234773216530246337457637264115439375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382513916973234773216530246337457637264115439375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382513916973234773216530246337457637264115439375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54654769181074862863176650428898629033047369373 : Int) * 382513916973234773216530246337457637264115439375 = (54654769181074862863176650428898629033047369373 : Int) * 382513916973234773216530246337457637264115439375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH4)) = q11EdgeS000G028082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 3 2 q11EdgeS000G028082P01LogH4 q11EdgeS000G028082P01LogH3 q11EdgeS000G028082P01LogH4_exact hBridge32
theorem q11EdgeS000G028082P01LogH2_exact : hsum (q11EdgeS000G028082P01LogY ^ 2) 2 4 = q11EdgeS000G028082P01LogH2 := by
  have hBridge1 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt2 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge6 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge8 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogH2 = N3.frac (5962151505739932951882485659993669315519158423599249442480948816811168) (29805786502152363590463857158921327165682736070113388508664547664484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P01LogH3 = N3.frac (54654769181074862863176650428898629033047369373) (382513916973234773216530246337457637264115439375) := rfl
  have hInt19 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382513916973234773216530246337457637264115439375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29805786502152363590463857158921327165682736070113388508664547664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18190641445513490041 : Int) * (54654769181074862863176650428898629033047369373 : Int) * (29805786502152363590463857158921327165682736070113388508664547664484375 : Int) = (994205309460233789714228209403882382611209576571740748039283914293 : Int) * 77920789753220746735225 * 382513916973234773216530246337457637264115439375 := rfl
  have hBridge23 : ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH3) = N3.frac (994205309460233789714228209403882382611209576571740748039283914293) (29805786502152363590463857158921327165682736070113388508664547664484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29805786502152363590463857158921327165682736070113388508664547664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29805786502152363590463857158921327165682736070113388508664547664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29805786502152363590463857158921327165682736070113388508664547664484375 + (994205309460233789714228209403882382611209576571740748039283914293 : Int) * 5) * (29805786502152363590463857158921327165682736070113388508664547664484375 : Int) = (5962151505739932951882485659993669315519158423599249442480948816811168 : Int) * 5 * 29805786502152363590463857158921327165682736070113388508664547664484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH3)) = N3.frac (5962151505739932951882485659993669315519158423599249442480948816811168) (29805786502152363590463857158921327165682736070113388508664547664484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29805786502152363590463857158921327165682736070113388508664547664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29805786502152363590463857158921327165682736070113388508664547664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5962151505739932951882485659993669315519158423599249442480948816811168 : Int) * 29805786502152363590463857158921327165682736070113388508664547664484375 = (5962151505739932951882485659993669315519158423599249442480948816811168 : Int) * 29805786502152363590463857158921327165682736070113388508664547664484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH3)) = q11EdgeS000G028082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 2 3 q11EdgeS000G028082P01LogH3 q11EdgeS000G028082P01LogH2 q11EdgeS000G028082P01LogH3_exact hBridge32
theorem q11EdgeS000G028082P01LogH1_exact : hsum (q11EdgeS000G028082P01LogY ^ 2) 1 5 = q11EdgeS000G028082P01LogH1 := by
  have hBridge1 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt2 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge6 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge8 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogH1 = N3.frac (774271929848151121940403804052271330993438739971409538247467611424461764398324554182903781013) (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P01LogH2 = N3.frac (5962151505739932951882485659993669315519158423599249442480948816811168) (29805786502152363590463857158921327165682736070113388508664547664484375) := rfl
  have hInt19 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29805786502152363590463857158921327165682736070113388508664547664484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18190641445513490041 : Int) * (5962151505739932951882485659993669315519158423599249442480948816811168 : Int) * (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 : Int) = (108455360284743485167165344323098408077239646228411747574506565133797714909321028145577888 : Int) * 77920789753220746735225 * 29805786502152363590463857158921327165682736070113388508664547664484375 := rfl
  have hBridge23 : ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH2) = N3.frac (108455360284743485167165344323098408077239646228411747574506565133797714909321028145577888) (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 + (108455360284743485167165344323098408077239646228411747574506565133797714909321028145577888 : Int) * 3) * (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 : Int) = (774271929848151121940403804052271330993438739971409538247467611424461764398324554182903781013 : Int) * 3 * 2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH2)) = N3.frac (774271929848151121940403804052271330993438739971409538247467611424461764398324554182903781013) (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (774271929848151121940403804052271330993438739971409538247467611424461764398324554182903781013 : Int) * 2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 = (774271929848151121940403804052271330993438739971409538247467611424461764398324554182903781013 : Int) * 2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH2)) = q11EdgeS000G028082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 1 4 q11EdgeS000G028082P01LogH2 q11EdgeS000G028082P01LogH1 q11EdgeS000G028082P01LogH2_exact hBridge32
theorem q11EdgeS000G028082P01LogH0_exact : hsum (q11EdgeS000G028082P01LogY ^ 2) 0 6 = q11EdgeS000G028082P01LogH0 := by
  have hBridge1 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt2 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge6 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge8 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P01LogH0 = N3.frac (180984372493632921945355381620134888984043292497360109051786008335170444253931935485610555529026413853785189848125908) (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P01LogH1 = N3.frac (774271929848151121940403804052271330993438739971409538247467611424461764398324554182903781013) (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375) := rfl
  have hInt19 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18190641445513490041 : Int) * (774271929848151121940403804052271330993438739971409538247467611424461764398324554182903781013 : Int) * (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 : Int) = (14084503057193491280395234501408279768853916538287445890831604421295452870218507063684505645000967867796420391533 : Int) * 77920789753220746735225 * 2322490423463599135365709916123844697756084500975543379499679314577983900050245699464274609375 := rfl
  have hBridge23 : ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH1) = N3.frac (14084503057193491280395234501408279768853916538287445890831604421295452870218507063684505645000967867796420391533) (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 + (14084503057193491280395234501408279768853916538287445890831604421295452870218507063684505645000967867796420391533 : Int) * 1) * (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 : Int) = (180984372493632921945355381620134888984043292497360109051786008335170444253931935485610555529026413853785189848125908 : Int) * 1 * 180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH1)) = N3.frac (180984372493632921945355381620134888984043292497360109051786008335170444253931935485610555529026413853785189848125908) (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180984372493632921945355381620134888984043292497360109051786008335170444253931935485610555529026413853785189848125908 : Int) * 180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 = (180984372493632921945355381620134888984043292497360109051786008335170444253931935485610555529026413853785189848125908 : Int) * 180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P01LogY ^ 2) * q11EdgeS000G028082P01LogH1)) = q11EdgeS000G028082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 0 5 q11EdgeS000G028082P01LogH1 q11EdgeS000G028082P01LogH0 q11EdgeS000G028082P01LogH1_exact hBridge32
theorem q11EdgeS000G028082P01LogP0_exact : (q11EdgeS000G028082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P01LogP0 := by
  have hBridge1 : q11EdgeS000G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P01LogP1_exact : (q11EdgeS000G028082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P01LogP1 := by
  have hBridge1 : q11EdgeS000G028082P01LogP1 = N3.frac (18190641445513490041) (77920789753220746735225) := rfl
  have hBridge2 : q11EdgeS000G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt4 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge8 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge10 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18190641445513490041 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 1 * 77920789753220746735225 := rfl
  have hBridge15 : (q11EdgeS000G028082P01LogP0 * (q11EdgeS000G028082P01LogY ^ 2)) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18190641445513490041 : Int) * 77920789753220746735225 = (18190641445513490041 : Int) * 77920789753220746735225 := rfl
  have hBridge19 : (q11EdgeS000G028082P01LogP0 * (q11EdgeS000G028082P01LogY ^ 2)) = q11EdgeS000G028082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 0 q11EdgeS000G028082P01LogP0 q11EdgeS000G028082P01LogP1 q11EdgeS000G028082P01LogP0_exact hBridge19
theorem q11EdgeS000G028082P01LogP2_exact : (q11EdgeS000G028082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P01LogP2 := by
  have hBridge1 : q11EdgeS000G028082P01LogP2 = N3.frac (330899436199233114468082370512206181681) (6071649475765631320897305497419962496255800625) := rfl
  have hBridge2 : q11EdgeS000G028082P01LogP1 = N3.frac (18190641445513490041) (77920789753220746735225) := rfl
  have hBridge3 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt4 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge8 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge10 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge9.trans hBridge8
  have hInt11 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6071649475765631320897305497419962496255800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18190641445513490041 : Int) * (18190641445513490041 : Int) * (6071649475765631320897305497419962496255800625 : Int) = (330899436199233114468082370512206181681 : Int) * 77920789753220746735225 * 77920789753220746735225 := rfl
  have hBridge15 : (q11EdgeS000G028082P01LogP1 * (q11EdgeS000G028082P01LogY ^ 2)) = N3.frac (330899436199233114468082370512206181681) (6071649475765631320897305497419962496255800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6071649475765631320897305497419962496255800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6071649475765631320897305497419962496255800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (330899436199233114468082370512206181681 : Int) * 6071649475765631320897305497419962496255800625 = (330899436199233114468082370512206181681 : Int) * 6071649475765631320897305497419962496255800625 := rfl
  have hBridge19 : (q11EdgeS000G028082P01LogP1 * (q11EdgeS000G028082P01LogY ^ 2)) = q11EdgeS000G028082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 1 q11EdgeS000G028082P01LogP1 q11EdgeS000G028082P01LogP2 q11EdgeS000G028082P01LogP1_exact hBridge19
theorem q11EdgeS000G028082P01LogP3_exact : (q11EdgeS000G028082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P01LogP3 := by
  have hBridge1 : q11EdgeS000G028082P01LogP3 = N3.frac (6019272998422816734320349394829956956497288312276830138921) (473107722256386723658156462840021066121948191589101404899437264515625) := rfl
  have hBridge2 : q11EdgeS000G028082P01LogP2 = N3.frac (330899436199233114468082370512206181681) (6071649475765631320897305497419962496255800625) := rfl
  have hBridge3 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt4 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge8 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge10 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge9.trans hBridge8
  have hInt11 : (6071649475765631320897305497419962496255800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (473107722256386723658156462840021066121948191589101404899437264515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330899436199233114468082370512206181681 : Int) * (18190641445513490041 : Int) * (473107722256386723658156462840021066121948191589101404899437264515625 : Int) = (6019272998422816734320349394829956956497288312276830138921 : Int) * 6071649475765631320897305497419962496255800625 * 77920789753220746735225 := rfl
  have hBridge15 : (q11EdgeS000G028082P01LogP2 * (q11EdgeS000G028082P01LogY ^ 2)) = N3.frac (6019272998422816734320349394829956956497288312276830138921) (473107722256386723658156462840021066121948191589101404899437264515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473107722256386723658156462840021066121948191589101404899437264515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473107722256386723658156462840021066121948191589101404899437264515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6019272998422816734320349394829956956497288312276830138921 : Int) * 473107722256386723658156462840021066121948191589101404899437264515625 = (6019272998422816734320349394829956956497288312276830138921 : Int) * 473107722256386723658156462840021066121948191589101404899437264515625 := rfl
  have hBridge19 : (q11EdgeS000G028082P01LogP2 * (q11EdgeS000G028082P01LogY ^ 2)) = q11EdgeS000G028082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 2 q11EdgeS000G028082P01LogP2 q11EdgeS000G028082P01LogP3 q11EdgeS000G028082P01LogP2_exact hBridge19
theorem q11EdgeS000G028082P01LogP4_exact : (q11EdgeS000G028082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P01LogP4 := by
  have hBridge1 : q11EdgeS000G028082P01LogP4 = N3.frac (109494436876970346459717626708716126058311194589037036430141300492229579985761) (36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625) := rfl
  have hBridge2 : q11EdgeS000G028082P01LogP3 = N3.frac (6019272998422816734320349394829956956497288312276830138921) (473107722256386723658156462840021066121948191589101404899437264515625) := rfl
  have hBridge3 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt4 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge8 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge10 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge9.trans hBridge8
  have hInt11 : (473107722256386723658156462840021066121948191589101404899437264515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6019272998422816734320349394829956956497288312276830138921 : Int) * (18190641445513490041 : Int) * (36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625 : Int) = (109494436876970346459717626708716126058311194589037036430141300492229579985761 : Int) * 473107722256386723658156462840021066121948191589101404899437264515625 * 77920789753220746735225 := rfl
  have hBridge15 : (q11EdgeS000G028082P01LogP3 * (q11EdgeS000G028082P01LogY ^ 2)) = N3.frac (109494436876970346459717626708716126058311194589037036430141300492229579985761) (36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109494436876970346459717626708716126058311194589037036430141300492229579985761 : Int) * 36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625 = (109494436876970346459717626708716126058311194589037036430141300492229579985761 : Int) * 36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625 := rfl
  have hBridge19 : (q11EdgeS000G028082P01LogP3 * (q11EdgeS000G028082P01LogY ^ 2)) = q11EdgeS000G028082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 3 q11EdgeS000G028082P01LogP3 q11EdgeS000G028082P01LogP4 q11EdgeS000G028082P01LogP3_exact hBridge19
theorem q11EdgeS000G028082P01LogP5_exact : (q11EdgeS000G028082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P01LogP5 := by
  have hBridge1 : q11EdgeS000G028082P01LogP5 = N3.frac (1991774041507377453227375898563995114403241441625840241226386793927182048169474843672946195306201) (2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625) := rfl
  have hBridge2 : q11EdgeS000G028082P01LogP4 = N3.frac (109494436876970346459717626708716126058311194589037036430141300492229579985761) (36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625) := rfl
  have hBridge3 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt4 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge8 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge10 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge9.trans hBridge8
  have hInt11 : (36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109494436876970346459717626708716126058311194589037036430141300492229579985761 : Int) * (18190641445513490041 : Int) * (2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625 : Int) = (1991774041507377453227375898563995114403241441625840241226386793927182048169474843672946195306201 : Int) * 36864927356565065640725554224188011075493404777389577452375862136158474603972153959750390625 * 77920789753220746735225 := rfl
  have hBridge15 : (q11EdgeS000G028082P01LogP4 * (q11EdgeS000G028082P01LogY ^ 2)) = N3.frac (1991774041507377453227375898563995114403241441625840241226386793927182048169474843672946195306201) (2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1991774041507377453227375898563995114403241441625840241226386793927182048169474843672946195306201 : Int) * 2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625 = (1991774041507377453227375898563995114403241441625840241226386793927182048169474843672946195306201 : Int) * 2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625 := rfl
  have hBridge19 : (q11EdgeS000G028082P01LogP4 * (q11EdgeS000G028082P01LogY ^ 2)) = q11EdgeS000G028082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 4 q11EdgeS000G028082P01LogP4 q11EdgeS000G028082P01LogP5 q11EdgeS000G028082P01LogP4_exact hBridge19
theorem q11EdgeS000G028082P01LogP6_exact : (q11EdgeS000G028082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P01LogP6 := by
  have hBridge1 : q11EdgeS000G028082P01LogP6 = N3.frac (36231647429542006708172811979272526345317157902799277813394861053339259322587162736130998698018134108519020159044241) (223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625) := rfl
  have hBridge2 : q11EdgeS000G028082P01LogP5 = N3.frac (1991774041507377453227375898563995114403241441625840241226386793927182048169474843672946195306201) (2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625) := rfl
  have hBridge3 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hInt4 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge8 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge10 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge9.trans hBridge8
  have hInt11 : (2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1991774041507377453227375898563995114403241441625840241226386793927182048169474843672946195306201 : Int) * (18190641445513490041 : Int) * (223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625 : Int) = (36231647429542006708172811979272526345317157902799277813394861053339259322587162736130998698018134108519020159044241 : Int) * 2872544253818662356413888672787833027051975215568600342950717090964272203191455825056299540053673220411387197265625 * 77920789753220746735225 := rfl
  have hBridge15 : (q11EdgeS000G028082P01LogP5 * (q11EdgeS000G028082P01LogY ^ 2)) = N3.frac (36231647429542006708172811979272526345317157902799277813394861053339259322587162736130998698018134108519020159044241) (223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36231647429542006708172811979272526345317157902799277813394861053339259322587162736130998698018134108519020159044241 : Int) * 223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625 = (36231647429542006708172811979272526345317157902799277813394861053339259322587162736130998698018134108519020159044241 : Int) * 223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625 := rfl
  have hBridge19 : (q11EdgeS000G028082P01LogP5 * (q11EdgeS000G028082P01LogY ^ 2)) = q11EdgeS000G028082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01LogY ^ 2) 5 q11EdgeS000G028082P01LogP5 q11EdgeS000G028082P01LogP6 q11EdgeS000G028082P01LogP5_exact hBridge19
def q11EdgeS000G028082P01LogPositive : QI := ⟨((1557848446745 : Rat) / 1099511627776), ((1557848446747 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P01LogPositive_exact : logPos q11EdgeS000G028082P01LogArgument q11EdgeS000G028082P01LogK = q11EdgeS000G028082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P01LogArgument q11EdgeS000G028082P01LogK q11EdgeS000G028082P01LogDown q11EdgeS000G028082P01LogUp q11EdgeS000G028082P01LogY q11EdgeS000G028082P01LogH0 q11EdgeS000G028082P01LogP6 q11EdgeS000G028082P01LogPositive
    q11EdgeS000G028082P01LogDown_exact q11EdgeS000G028082P01LogUp_exact q11EdgeS000G028082P01LogY_exact q11EdgeS000G028082P01LogH0_exact q11EdgeS000G028082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P01LogDown = N3.frac (141704002293) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G028082P01LogUp = N3.frac (1133632018345) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P01LogY = N3.frac (4265048821) (279142955765) := rfl
  have hBridge7 : q11EdgeS000G028082P01LogH0 = N3.frac (180984372493632921945355381620134888984043292497360109051786008335170444253931935485610555529026413853785189848125908) (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375) := rfl
  have hBridge8 : q11EdgeS000G028082P01LogP6 = N3.frac (36231647429542006708172811979272526345317157902799277813394861053339259322587162736130998698018134108519020159044241) (223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141704002293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141704002292 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (279142955765 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279142955764 rfl
  have hInt15 : (0 : Int) * 279142955765 ≤ (4265048821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4265048821 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G028082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4265048821 : Int) * (180984372493632921945355381620134888984043292497360109051786008335170444253931935485610555529026413853785189848125908 : Int) * (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 : Int) = (771907184523393923749822996804961378122359732478823878723751342794214876099278626057151362324229137684944590349010572974954468 : Int) * 279142955765 * 180970287990575728454074986385633480704274438580821821605895176730749148801061716978546871023381412885917393427734375 := rfl
  have hBridge21 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0) = N3.frac (771907184523393923749822996804961378122359732478823878723751342794214876099278626057151362324229137684944590349010572974954468) (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (771907184523393923749822996804961378122359732478823878723751342794214876099278626057151362324229137684944590349010572974954468 : Int) * (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 : Int) = (1543814369046787847499645993609922756244719464957647757447502685588429752198557252114302724648458275369889180698021145949908936 : Int) * 1 * 50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) = N3.frac (1543814369046787847499645993609922756244719464957647757447502685588429752198557252114302724648458275369889180698021145949908936) (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (62480823723506931222487756886956523930477626032985383169879510180307906326821365837917342205550629845023481877335675905914869988380181753262939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4265048821 : Int) * (36231647429542006708172811979272526345317157902799277813394861053339259322587162736130998698018134108519020159044241 : Int) * (62480823723506931222487756886956523930477626032985383169879510180307906326821365837917342205550629845023481877335675905914869988380181753262939453125 : Int) = (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861 : Int) * 279142955765 * 223830916858626361627641973775803920940751044615511912306770906203340016520446497386171797547708860218328647449885527674350374765869140625 := rfl
  have hBridge31 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) = N3.frac (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861) (62480823723506931222487756886956523930477626032985383169879510180307906326821365837917342205550629845023481877335675905914869988380181753262939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (279142955765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4265048821 : Int) * (4265048821 : Int) * (77920789753220746735225 : Int) = (18190641445513490041 : Int) * 279142955765 * 279142955765 := rfl
  have hBridge36 : (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) = N3.frac (18190641445513490041) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G028082P01LogY ^ 2) = (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogY) := pow_two q11EdgeS000G028082P01LogY
  have hBridge38 : (q11EdgeS000G028082P01LogY ^ 2) = N3.frac (18190641445513490041) (77920789753220746735225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77920789753220746735225 - (18190641445513490041 : Int) * 1) * (77920789753220746735225 : Int) = (77902599111775233245184 : Int) * 1 * 77920789753220746735225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2)) = N3.frac (77902599111775233245184) (77920789753220746735225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (62480823723506931222487756886956523930477626032985383169879510180307906326821365837917342205550629845023481877335675905914869988380181753262939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77920789753220746735225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62466237548685369313079105378306394477886007675326334391502864962865626669948765053644859292087192427779305203153706676789446463452715417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77902599111775233245184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861 : Int) * 77920789753220746735225 * (62466237548685369313079105378306394477886007675326334391502864962865626669948765053644859292087192427779305203153706676789446463452715417600000000000 : Int) = (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861 : Int) * 62480823723506931222487756886956523930477626032985383169879510180307906326821365837917342205550629845023481877335675905914869988380181753262939453125 * (77902599111775233245184 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))) = N3.frac (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861) (62466237548685369313079105378306394477886007675326334391502864962865626669948765053644859292087192427779305203153706676789446463452715417600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (62466237548685369313079105378306394477886007675326334391502864962865626669948765053644859292087192427779305203153706676789446463452715417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861 : Int) * (31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000 : Int) = (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861 : Int) * 1 * 62466237548685369313079105378306394477886007675326334391502864962865626669948765053644859292087192427779305203153706676789446463452715417600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2)))) = N3.frac (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861) (31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G028082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G028082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G028082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G028082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133632018345 : Int) * 137438953472 - (141704002293 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G028082P01LogUp - q11EdgeS000G028082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133632018344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141704002293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1133632018344 : Int) = (1 : Int) * 1099511627776 * (141704002293 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G028082P01LogUp - q11EdgeS000G028082P01LogDown) / q11EdgeS000G028082P01LogDown) = N3.frac (1) (1133632018344) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (93699356323028053969618658067459591716829011512989501587254297444298440004923147580467288938130788641668957804730560015184169695179073126400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1543814369046787847499645993609922756244719464957647757447502685588429752198557252114302724648458275369889180698021145949908936 : Int) * 31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000 - (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861 : Int) * 50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875) * (93699356323028053969618658067459591716829011512989501587254297444298440004923147580467288938130788641668957804730560015184169695179073126400000000000 : Int) = (2863503616544050883554521084535005252916061734528782302201976207127030779060176274689618294599436034728743768497599623557859976426433262686226439089 : Int) * 50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 * 31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) = N3.frac (2863503616544050883554521084535005252916061734528782302201976207127030779060176274689618294599436034728743768497599623557859976426433262686226439089) (93699356323028053969618658067459591716829011512989501587254297444298440004923147580467288938130788641668957804730560015184169695179073126400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G028082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (93699356323028053969618658067459591716829011512989501587254297444298440004923147580467288938130788641668957804730560015184169695179073126400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2863503616544050883554521084535005252916061734528782302201976207127030779060176274689618294599436034728743768497599623557859976426433262686226439089 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 93699356323028053969618658067459591716829011512989501587254297444298440004923147580467288938130788641668957804730560015184169695179073126400000000000) * (915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 : Int) = (1296468680934777444925349963662126230429871153959080246945995900408357546157273365439778055317589446199648951088092419206608689200899196916569090752535499049 : Int) * 93699356323028053969618658067459591716829011512989501587254297444298440004923147580467288938130788641668957804730560015184169695179073126400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) + ((q11EdgeS000G028082P01LogK : Rat) * L2.lo)) = N3.frac (1296468680934777444925349963662126230429871153959080246945995900408357546157273365439778055317589446199648951088092419206608689200899196916569090752535499049) (915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1543814369046787847499645993609922756244719464957647757447502685588429752198557252114302724648458275369889180698021145949908936 : Int) * 31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000 + (154529745152255816280666542796450964926786383184404892437671210143003426086813637097470650098534777916158932985406872563889861 : Int) * 50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875) * (18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000 : Int) = (572700723308810176711089652601183757562749146757112201598307385085227441682960460390095263031191383310265718479638166445071386004869140784321955651 : Int) * 50516581095332591304738505758637863935736260655186555125881118581378366959086173647577458672058918017936839945042158364794921875 * 31233118774342684656539552689153197238943003837663167195751432481432813334974382526822429646043596213889652601576853338394723231726357708800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) = N3.frac (572700723308810176711089652601183757562749146757112201598307385085227441682960460390095263031191383310265718479638166445071386004869140784321955651) (18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133632018344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((572700723308810176711089652601183757562749146757112201598307385085227441682960460390095263031191383310265718479638166445071386004869140784321955651 : Int) * 1133632018344 + (1 : Int) * 18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000) * (18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000 : Int) = (572700723325341000612818059298081727243911607337019636660810835526717770634649450918945707668305456805373119765137889794217481815767961904321955651 : Int) * 18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000 * 1133632018344 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) + ((q11EdgeS000G028082P01LogUp - q11EdgeS000G028082P01LogDown) / q11EdgeS000G028082P01LogDown)) = N3.frac (572700723325341000612818059298081727243911607337019636660810835526717770634649450918945707668305456805373119765137889794217481815767961904321955651) (18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G028082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((572700723325341000612818059298081727243911607337019636660810835526717770634649450918945707668305456805373119765137889794217481815767961904321955651 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000) * (915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 : Int) = (1296468680935584614063015666050812358274038474450205589373102697220198728552659884724872851447979461282256923824463038373567335180018998350804946988437434071 : Int) * 18739871264605610793923731613491918343365802302597900317450859488859688000984629516093457787626157728333791560946112003036833939035814625280000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) + ((q11EdgeS000G028082P01LogUp - q11EdgeS000G028082P01LogDown) / q11EdgeS000G028082P01LogDown)) + ((q11EdgeS000G028082P01LogK : Rat) * L2.hi)) = N3.frac (1296468680935584614063015666050812358274038474450205589373102697220198728552659884724872851447979461282256923824463038373567335180018998350804946988437434071) (915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557848446745 : Int) * 915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 ≤ (1296468680934777444925349963662126230429871153959080246945995900408357546157273365439778055317589446199648951088092419206608689200899196916569090752535499049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478573886770539017028850137521767579819877660753331757336419179292633032131214538850201968600154074014034117968242816555536335106448718488575358590489985024 rfl
  have hInt114 : (1296468680934777444925349963662126230429871153959080246945995900408357546157273365439778055317589446199648951088092419206608689200899196916569090752535499049 : Int) * 1099511627776 < ((1557848446745 : Int)+1) * 915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436458889821531822518207070168267495539780654803206344101611069186843921041863074240298899936279408814764298093579058592746572073034417511424641409510014975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) + ((q11EdgeS000G028082P01LogK : Rat) * L2.lo))) = N3.frac (1557848446745) 1099511627776 := root129_rdn_cert (1557848446745 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557848446747 : Int)-1) * 915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 < (1296468680935584614063015666050812358274038474450205589373102697220198728552659884724872851447979461282256923824463038373567335180018998350804946988437434071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451032962623834843792448801722580724961724359270382444679174577957102730799532033551692525279203801827524100590106897186183610597531287130232186137892356095 rfl
  have hInt118 : (1296468680935584614063015666050812358274038474450205589373102697220198728552659884724872851447979461282256923824463038373567335180018998350804946988437434071 : Int) * 1099511627776 ≤ (1557848446747 : Int) * 915032776592070839547057207690035075359658315556538101438030248479476953173077613090500868536433482828798416061821875148282907179483136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463999813968235995754608405967454350397933956286155656758855670522374222373545579538808343257229681001274315471714977962099296581951848869767813862107643904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) + ((q11EdgeS000G028082P01LogUp - q11EdgeS000G028082P01LogDown) / q11EdgeS000G028082P01LogDown)) + ((q11EdgeS000G028082P01LogK : Rat) * L2.hi))) = N3.frac (1557848446747) 1099511627776 := root129_rup_cert (1557848446747 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G028082P01LogPositive.lo = N3.frac (1557848446745) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G028082P01LogPositive.hi = N3.frac (1557848446747) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557848446745 : Int) * 1099511627776 = (1557848446745 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) + ((q11EdgeS000G028082P01LogK : Rat) * L2.lo))) = q11EdgeS000G028082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557848446747 : Int) * 1099511627776 = (1557848446747 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P01LogY * q11EdgeS000G028082P01LogP6) / ((1 : Rat) - (q11EdgeS000G028082P01LogY ^ 2))))) + ((q11EdgeS000G028082P01LogUp - q11EdgeS000G028082P01LogDown) / q11EdgeS000G028082P01LogDown)) + ((q11EdgeS000G028082P01LogK : Rat) * L2.hi))) = q11EdgeS000G028082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G028082P01LogValue : QI := ⟨((1557848446745 : Rat) / 1099511627776), ((1557848446747 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P01LogValue_exact : logI q11EdgeS000G028082P01LogArgument = q11EdgeS000G028082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P01LogArgument q11EdgeS000G028082P01LogK q11EdgeS000G028082P01LogPositive q11EdgeS000G028082P01LogValue q11EdgeS000G028082P01LogK_exact q11EdgeS000G028082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P01LogArgument = N3.frac (25800454290417753209509289861581928343991409) (6255976153454054316806392188541123506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6255976153454054316806392188541123506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6255976153454054316806392188541123506249999 rfl
  have hInt7 : (0 : Int) * 6255976153454054316806392188541123506250000 < (25800454290417753209509289861581928343991409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800454290417753209509289861581928343991408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P01LogPositive.lo = N3.frac (1557848446745) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082P01LogPositive.hi = N3.frac (1557848446747) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082P01LogValue.lo = N3.frac (1557848446745) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082P01LogValue.hi = N3.frac (1557848446747) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1557848446745 : Int) * 1099511627776 = (1557848446745 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082P01LogPositive.lo = q11EdgeS000G028082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1557848446747 : Int) * 1099511627776 = (1557848446747 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082P01LogPositive.hi = q11EdgeS000G028082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P01AtanMagnitude : Rat := ((5077872414827153071847 : Rat) / 125164009025000000000)
def q11EdgeS000G028082P01AtanReduced : Rat := ((125164009025000000000 : Rat) / 5077872414827153071847)
def q11EdgeS000G028082P01AtanRatio : Rat := ((125164009025000000000 : Rat) / 5077872414827153071847)
def q11EdgeS000G028082P01AtanDown : Rat := ((27101760749 : Rat) / 1099511627776)
def q11EdgeS000G028082P01AtanUp : Rat := ((13550880375 : Rat) / 549755813888)
def q11EdgeS000G028082P01AtanIndex : Nat := 0
theorem q11EdgeS000G028082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P01AtanArgument = q11EdgeS000G028082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P01AtanArgument = N3.frac (5077872414827153071847) (125164009025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125164009025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125164009024999999999 rfl
  have hInt5 : (0 : Int) * 125164009025000000000 ≤ (5077872414827153071847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077872414827153071847 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P01AtanMagnitude = N3.frac (5077872414827153071847) (125164009025000000000) := rfl
  have hInt8 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077872414827153071847 : Int) * 125164009025000000000 = (5077872414827153071847 : Int) * 125164009025000000000 := rfl
  have hBridge11 : q11EdgeS000G028082P01AtanArgument = q11EdgeS000G028082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P01AtanMagnitude = q11EdgeS000G028082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P01AtanMagnitude = N3.frac (5077872414827153071847) (125164009025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125164009025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125164009024999999999 rfl
  have hInt5 : (1 : Int) * 125164009025000000000 < (5077872414827153071847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4952708405802153071846 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125164009025000000000 * (5077872414827153071847 : Int) = (125164009025000000000 : Int) * 1 * (5077872414827153071847 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P01AtanMagnitude) = N3.frac (125164009025000000000) (5077872414827153071847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P01AtanReduced = N3.frac (125164009025000000000) (5077872414827153071847) := rfl
  have hInt14 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125164009025000000000 : Int) * 5077872414827153071847 = (125164009025000000000 : Int) * 5077872414827153071847 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P01AtanMagnitude) = q11EdgeS000G028082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P01AtanIndex_exact : atIdx q11EdgeS000G028082P01AtanReduced = q11EdgeS000G028082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P01AtanReduced = N3.frac (125164009025000000000) (5077872414827153071847) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5077872414827153071847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5077872414827153071846 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (125164009025000000000 : Int) * 8 < (1 : Int) * 5077872414827153071847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4076560342627153071846 rfl
  have hBridge13 : q11EdgeS000G028082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P01AtanIndex]
theorem q11EdgeS000G028082P01AtanRatio_exact : (q11EdgeS000G028082P01AtanReduced - (q11EdgeS000G028082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P01AtanReduced * ((q11EdgeS000G028082P01AtanIndex : Rat) / 4)) = q11EdgeS000G028082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P01AtanReduced = N3.frac (125164009025000000000) (5077872414827153071847) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125164009025000000000 : Int) * 1 - (0 : Int) * 5077872414827153071847) * (5077872414827153071847 : Int) = (125164009025000000000 : Int) * 5077872414827153071847 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P01AtanReduced - ((q11EdgeS000G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (125164009025000000000) (5077872414827153071847) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125164009025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5077872414827153071847 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P01AtanReduced * ((q11EdgeS000G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P01AtanReduced * ((q11EdgeS000G028082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (125164009025000000000 : Int) * 1 * (5077872414827153071847 : Int) = (125164009025000000000 : Int) * 5077872414827153071847 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P01AtanReduced - ((q11EdgeS000G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P01AtanReduced * ((q11EdgeS000G028082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (125164009025000000000) (5077872414827153071847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P01AtanRatio = N3.frac (125164009025000000000) (5077872414827153071847) := rfl
  have hInt35 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5077872414827153071847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (125164009025000000000 : Int) * 5077872414827153071847 = (125164009025000000000 : Int) * 5077872414827153071847 := rfl
  have hBridge38 : ((q11EdgeS000G028082P01AtanReduced - ((q11EdgeS000G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P01AtanReduced * ((q11EdgeS000G028082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P01AtanDown_exact : rdn q11EdgeS000G028082P01AtanRatio = q11EdgeS000G028082P01AtanDown := by
  have hBridge1 : q11EdgeS000G028082P01AtanRatio = N3.frac (125164009025000000000) (5077872414827153071847) := rfl
  have hInt2 : 0 < (5077872414827153071847 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27101760749 : Int) * 5077872414827153071847 ≤ (125164009025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1455321936402198466597 rfl
  have hInt4 : (125164009025000000000 : Int) * 1099511627776 < ((27101760749 : Int)+1) * 5077872414827153071847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3622550478424954605249 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P01AtanRatio) = N3.frac (27101760749) 1099511627776 := root129_rdn_cert (27101760749 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27101760749 : Int) * 1099511627776 = (27101760749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P01AtanRatio) = q11EdgeS000G028082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P01AtanUp_exact : rup q11EdgeS000G028082P01AtanRatio = q11EdgeS000G028082P01AtanUp := by
  have hBridge1 : q11EdgeS000G028082P01AtanRatio = N3.frac (125164009025000000000) (5077872414827153071847) := rfl
  have hInt2 : 0 < (5077872414827153071847 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27101760750 : Int)-1) * 5077872414827153071847 < (125164009025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1455321936402198466596 rfl
  have hInt4 : (125164009025000000000 : Int) * 1099511627776 ≤ (27101760750 : Int) * 5077872414827153071847 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3622550478424954605250 rfl
  have hBridge5 : (rup q11EdgeS000G028082P01AtanRatio) = N3.frac (27101760750) 1099511627776 := root129_rup_cert (27101760750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P01AtanUp = N3.frac (13550880375) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27101760750 : Int) * 549755813888 = (13550880375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P01AtanRatio) = q11EdgeS000G028082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P01AtanH0 : Rat := ((1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G028082P01AtanH1 : Rat := ((352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G028082P01AtanH2 : Rat := ((174841984832110094297347080061471985627234176525478857340953254010075466299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G028082P01AtanH3 : Rat := ((144620322965036960269638065105737355944804617913135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G028082P01AtanH4 : Rat := ((13291573466839656588398927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G028082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P01AtanP1 : Rat := ((734505435696037041001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G028082P01AtanP2 : Rat := ((539498235067025204637572243315427755082001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G028082P01AtanP3 : Rat := ((396264386205148357249598176263746392323218541715299116154123001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G028082P01AtanP4 : Rat := ((291058345640435184209460457964036080025910368246003319230074721672556807682234164001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G028082P01AtanP5 : Rat := ((213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G028082P01AtanP6 : Rat := ((157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G028082P01AtanH6_exact : hsum (-q11EdgeS000G028082P01AtanDown ^ 2) 6 0 = q11EdgeS000G028082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge8 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (-734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P01AtanH5_exact : hsum (-q11EdgeS000G028082P01AtanDown ^ 2) 5 1 = q11EdgeS000G028082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge8 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (-734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-734505435696037041001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH6)) = q11EdgeS000G028082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P01AtanDown ^ 2) 5 0 q11EdgeS000G028082P01AtanH6 q11EdgeS000G028082P01AtanH5 q11EdgeS000G028082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_308a1ea9e363bc01 : q11EdgeS000G028082P01AtanH4 = N3.frac (13291573466839656588398927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanH4_exact : hsum (-q11EdgeS000G028082P01AtanDown ^ 2) 4 2 = q11EdgeS000G028082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge8 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (-734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P01AtanH4 = N3.frac (13291573466839656588398927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_308a1ea9e363bc01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-734505435696037041001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-734505435696037041001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH5) = N3.frac (-734505435696037041001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-734505435696037041001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291573466839656588398927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH5)) = N3.frac (13291573466839656588398927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291573466839656588398927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291573466839656588398927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH5)) = q11EdgeS000G028082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P01AtanDown ^ 2) 4 1 q11EdgeS000G028082P01AtanH5 q11EdgeS000G028082P01AtanH4 q11EdgeS000G028082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0af0bc123afa68a3 : q11EdgeS000G028082P01AtanH3 = N3.frac (144620322965036960269638065105737355944804617913135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanH3_exact : hsum (-q11EdgeS000G028082P01AtanDown ^ 2) 3 3 = q11EdgeS000G028082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge8 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (-734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P01AtanH3 = N3.frac (144620322965036960269638065105737355944804617913135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0af0bc123afa68a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P01AtanH4 = N3.frac (13291573466839656588398927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_308a1ea9e363bc01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-734505435696037041001 : Int) * (13291573466839656588398927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9762732960346947503819047596380428733243405927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH4) = N3.frac (-9762732960346947503819047596380428733243405927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9762732960346947503819047596380428733243405927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144620322965036960269638065105737355944804617913135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH4)) = N3.frac (144620322965036960269638065105737355944804617913135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144620322965036960269638065105737355944804617913135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144620322965036960269638065105737355944804617913135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH4)) = q11EdgeS000G028082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P01AtanDown ^ 2) 3 2 q11EdgeS000G028082P01AtanH4 q11EdgeS000G028082P01AtanH3 q11EdgeS000G028082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc1364a7fd0659c8 : q11EdgeS000G028082P01AtanH2 = N3.frac (174841984832110094297347080061471985627234176525478857340953254010075466299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanH2_exact : hsum (-q11EdgeS000G028082P01AtanDown ^ 2) 2 4 = q11EdgeS000G028082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge8 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (-734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P01AtanH2 = N3.frac (174841984832110094297347080061471985627234176525478857340953254010075466299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc1364a7fd0659c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P01AtanH3 = N3.frac (144620322965036960269638065105737355944804617913135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0af0bc123afa68a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-734505435696037041001 : Int) * (144620322965036960269638065105737355944804617913135 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-15174916189990866279874502415389487937345853041483902617151983578778305 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH3) = N3.frac (-15174916189990866279874502415389487937345853041483902617151983578778305) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-15174916189990866279874502415389487937345853041483902617151983578778305 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174841984832110094297347080061471985627234176525478857340953254010075466299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH3)) = N3.frac (174841984832110094297347080061471985627234176525478857340953254010075466299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174841984832110094297347080061471985627234176525478857340953254010075466299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174841984832110094297347080061471985627234176525478857340953254010075466299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH3)) = q11EdgeS000G028082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P01AtanDown ^ 2) 2 3 q11EdgeS000G028082P01AtanH3 q11EdgeS000G028082P01AtanH2 q11EdgeS000G028082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4203355564cf6c4 : q11EdgeS000G028082P01AtanH1 = N3.frac (352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanH1_exact : hsum (-q11EdgeS000G028082P01AtanDown ^ 2) 1 5 = q11EdgeS000G028082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge8 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (-734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P01AtanH1 = N3.frac (352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4203355564cf6c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P01AtanH2 = N3.frac (174841984832110094297347080061471985627234176525478857340953254010075466299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc1364a7fd0659c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-734505435696037041001 : Int) * (174841984832110094297347080061471985627234176525478857340953254010075466299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-128422388247068924545047570192319853393719792736149713923013012299519684654610100068461256725299 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH2) = N3.frac (-128422388247068924545047570192319853393719792736149713923013012299519684654610100068461256725299) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-128422388247068924545047570192319853393719792736149713923013012299519684654610100068461256725299 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH2)) = N3.frac (352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH2)) = q11EdgeS000G028082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P01AtanDown ^ 2) 1 4 q11EdgeS000G028082P01AtanH2 q11EdgeS000G028082P01AtanH1 q11EdgeS000G028082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_809acba46a949c26 : q11EdgeS000G028082P01AtanH0 = N3.frac (1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanH0_exact : hsum (-q11EdgeS000G028082P01AtanDown ^ 2) 0 6 = q11EdgeS000G028082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge8 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (-734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P01AtanH0 = N3.frac (1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_809acba46a949c26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P01AtanH1 = N3.frac (352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4203355564cf6c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-734505435696037041001 : Int) * (352309438538703094670633533947783779056052526396111557327338852278366735069151080653720283087809741 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-258773197653696300004102441008533529580568853899345259115624395879541414532994399018922116192971799573217490579704190741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH1) = N3.frac (-258773197653696300004102441008533529580568853899345259115624395879541414532994399018922116192971799573217490579704190741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-258773197653696300004102441008533529580568853899345259115624395879541414532994399018922116192971799573217490579704190741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH1)) = N3.frac (1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P01AtanDown ^ 2)) * q11EdgeS000G028082P01AtanH1)) = q11EdgeS000G028082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P01AtanDown ^ 2) 0 5 q11EdgeS000G028082P01AtanH1 q11EdgeS000G028082P01AtanH0 q11EdgeS000G028082P01AtanH1_exact hBridge33
theorem q11EdgeS000G028082P01AtanP0_exact : (q11EdgeS000G028082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ded972330178c1cf : q11EdgeS000G028082P01AtanP1 = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanP1_exact : (q11EdgeS000G028082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P01AtanP1 = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ded972330178c1cf
  have hBridge2 : q11EdgeS000G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge10 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (734505435696037041001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P01AtanP0 * (q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (734505435696037041001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (734505435696037041001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P01AtanP0 * (q11EdgeS000G028082P01AtanDown ^ 2)) = q11EdgeS000G028082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01AtanDown ^ 2) 0 q11EdgeS000G028082P01AtanP0 q11EdgeS000G028082P01AtanP1 q11EdgeS000G028082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24070ad44b0a68f4 : q11EdgeS000G028082P01AtanP2 = N3.frac (539498235067025204637572243315427755082001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanP2_exact : (q11EdgeS000G028082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P01AtanP2 = N3.frac (539498235067025204637572243315427755082001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24070ad44b0a68f4
  have hBridge2 : q11EdgeS000G028082P01AtanP1 = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ded972330178c1cf
  have hBridge3 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge10 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (734505435696037041001 : Int) * (734505435696037041001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (539498235067025204637572243315427755082001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P01AtanP1 * (q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (539498235067025204637572243315427755082001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (539498235067025204637572243315427755082001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (539498235067025204637572243315427755082001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P01AtanP1 * (q11EdgeS000G028082P01AtanDown ^ 2)) = q11EdgeS000G028082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01AtanDown ^ 2) 1 q11EdgeS000G028082P01AtanP1 q11EdgeS000G028082P01AtanP2 q11EdgeS000G028082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e5b2e6d89ad9165 : q11EdgeS000G028082P01AtanP3 = N3.frac (396264386205148357249598176263746392323218541715299116154123001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanP3_exact : (q11EdgeS000G028082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P01AtanP3 = N3.frac (396264386205148357249598176263746392323218541715299116154123001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e5b2e6d89ad9165
  have hBridge2 : q11EdgeS000G028082P01AtanP2 = N3.frac (539498235067025204637572243315427755082001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24070ad44b0a68f4
  have hBridge3 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge10 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (539498235067025204637572243315427755082001 : Int) * (734505435696037041001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (396264386205148357249598176263746392323218541715299116154123001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P01AtanP2 * (q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (396264386205148357249598176263746392323218541715299116154123001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396264386205148357249598176263746392323218541715299116154123001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (396264386205148357249598176263746392323218541715299116154123001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P01AtanP2 * (q11EdgeS000G028082P01AtanDown ^ 2)) = q11EdgeS000G028082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01AtanDown ^ 2) 2 q11EdgeS000G028082P01AtanP2 q11EdgeS000G028082P01AtanP3 q11EdgeS000G028082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7a01bf2e663b9ea : q11EdgeS000G028082P01AtanP4 = N3.frac (291058345640435184209460457964036080025910368246003319230074721672556807682234164001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanP4_exact : (q11EdgeS000G028082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P01AtanP4 = N3.frac (291058345640435184209460457964036080025910368246003319230074721672556807682234164001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7a01bf2e663b9ea
  have hBridge2 : q11EdgeS000G028082P01AtanP3 = N3.frac (396264386205148357249598176263746392323218541715299116154123001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e5b2e6d89ad9165
  have hBridge3 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge10 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (396264386205148357249598176263746392323218541715299116154123001 : Int) * (734505435696037041001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (291058345640435184209460457964036080025910368246003319230074721672556807682234164001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P01AtanP3 * (q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (291058345640435184209460457964036080025910368246003319230074721672556807682234164001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291058345640435184209460457964036080025910368246003319230074721672556807682234164001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (291058345640435184209460457964036080025910368246003319230074721672556807682234164001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P01AtanP3 * (q11EdgeS000G028082P01AtanDown ^ 2)) = q11EdgeS000G028082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01AtanDown ^ 2) 3 q11EdgeS000G028082P01AtanP3 q11EdgeS000G028082P01AtanP4 q11EdgeS000G028082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_918f6e8d64cb1abf : q11EdgeS000G028082P01AtanP5 = N3.frac (213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanP5_exact : (q11EdgeS000G028082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P01AtanP5 = N3.frac (213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_918f6e8d64cb1abf
  have hBridge2 : q11EdgeS000G028082P01AtanP4 = N3.frac (291058345640435184209460457964036080025910368246003319230074721672556807682234164001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7a01bf2e663b9ea
  have hBridge3 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge10 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291058345640435184209460457964036080025910368246003319230074721672556807682234164001 : Int) * (734505435696037041001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P01AtanP4 * (q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P01AtanP4 * (q11EdgeS000G028082P01AtanDown ^ 2)) = q11EdgeS000G028082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01AtanDown ^ 2) 4 q11EdgeS000G028082P01AtanP4 q11EdgeS000G028082P01AtanP5 q11EdgeS000G028082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a51bbd075c122e36 : q11EdgeS000G028082P01AtanP6 = N3.frac (157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanP6_exact : (q11EdgeS000G028082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P01AtanP6 = N3.frac (157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a51bbd075c122e36
  have hBridge2 : q11EdgeS000G028082P01AtanP5 = N3.frac (213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_918f6e8d64cb1abf
  have hBridge3 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27101760749 : Int) * (27101760749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (734505435696037041001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P01AtanDown ^ 2) = (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanDown) := pow_two q11EdgeS000G028082P01AtanDown
  have hBridge10 : (q11EdgeS000G028082P01AtanDown ^ 2) = N3.frac (734505435696037041001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213783936977595588225289698707256751867128124315978747127724319285930876389945832446636738023046995205001 : Int) * (734505435696037041001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P01AtanP5 * (q11EdgeS000G028082P01AtanDown ^ 2)) = N3.frac (157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P01AtanP5 * (q11EdgeS000G028082P01AtanDown ^ 2)) = q11EdgeS000G028082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P01AtanDown ^ 2) 5 q11EdgeS000G028082P01AtanP5 q11EdgeS000G028082P01AtanP6 q11EdgeS000G028082P01AtanP5_exact hBridge19
def q11EdgeS000G028082P01AtanSeries : QI := ⟨((544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Rat) / (6435 * 2 ^ 520)), ((544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G028082P01AtanShifted : QI := ⟨((544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Rat) / (6435 * 2 ^ 520)), ((544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G028082P01AtanPositive : QI := ⟨((651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401 : Rat) / (122737884521484375 * 2 ^ 520)), ((651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G028082P01AtanValue : QI := ⟨((1700012552155 : Rat) / 1099511627776), ((1700012552157 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_009222b877daf14b : q11EdgeS000G028082P01AtanSeries.lo = N3.frac (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50aecb97e1d6bbde : q11EdgeS000G028082P01AtanSeries.hi = N3.frac (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanSeries_exact : atser q11EdgeS000G028082P01AtanRatio = q11EdgeS000G028082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P01AtanRatio q11EdgeS000G028082P01AtanDown q11EdgeS000G028082P01AtanUp q11EdgeS000G028082P01AtanH0 q11EdgeS000G028082P01AtanP6 q11EdgeS000G028082P01AtanSeries
    q11EdgeS000G028082P01AtanDown_exact q11EdgeS000G028082P01AtanUp_exact q11EdgeS000G028082P01AtanH0_exact q11EdgeS000G028082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P01AtanDown = N3.frac (27101760749) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082P01AtanUp = N3.frac (13550880375) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082P01AtanH0 = N3.frac (1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_809acba46a949c26
  have hBridge7 : q11EdgeS000G028082P01AtanP6 = N3.frac (157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a51bbd075c122e36
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27101760749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27101760749 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (27101760749 : Int) * (1277954916455366055579675887700482344263623798596566293592060757091741031483803396942655527757475254761198852635930305030379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (34634828393781613975536212415422664266131384773306701661849722444572170479140516132493328186005422850825834432552291127971922834793871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanH0) = N3.frac (34634828393781613975536212415422664266131384773306701661849722444572170479140516132493328186005422850825834432552291127971922834793871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27101760749 : Int) * (157025463774542971690927188609955237031057809647016388678445275991176010749374677739934621791427944606392630764888131437246001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4255666550718430095586988639686204713615313839441422307645216163202126078477804717466684162693081933795278054946695007961906626559014749 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanP6) = N3.frac (4255666550718430095586988639686204713615313839441422307645216163202126078477804717466684162693081933795278054946695007961906626559014749) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4255666550718430095586988639686204713615313839441422307645216163202126078477804717466684162693081933795278054946695007961906626559014749 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4255666550718430095586988639686204713615313839441422307645216163202126078477804717466684162693081933795278054946695007961906626559014749 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanP6) / (13 : Rat)) = N3.frac (4255666550718430095586988639686204713615313839441422307645216163202126078477804717466684162693081933795278054946695007961906626559014749) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((34634828393781613975536212415422664266131384773306701661849722444572170479140516132493328186005422850825834432552291127971922834793871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4255666550718430095586988639686204713615313839441422307645216163202126078477804717466684162693081933795278054946695007961906626559014749 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanH0) - ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanP6) / (13 : Rat))) = N3.frac (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((34634828393781613975536212415422664266131384773306701661849722444572170479140516132493328186005422850825834432552291127971922834793871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4255666550718430095586988639686204713615313839441422307645216163202126078477804717466684162693081933795278054946695007961906626559014749 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (544322197941138086267707376432463632247533982646192947988276495088378539379553369247022490539210151184148705099301753305144292956406836129522028426234070715603 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanH0) + ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanP6) / (13 : Rat))) = N3.frac (544322197941138086267707376432463632247533982646192947988276495088378539379553369247022490539210151184148705099301753305144292956406836129522028426234070715603) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13550880375 : Int) * 1099511627776 - (27101760749 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G028082P01AtanUp - q11EdgeS000G028082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((544322197941138086267707376432463632247533982646192947988276495088378539379553369247022490539210151184148705099301753305144292956406836129522028426234070715603 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanH0) + ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P01AtanUp - q11EdgeS000G028082P01AtanDown)) = N3.frac (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P01AtanSeries.lo = N3.frac (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_009222b877daf14b
  have hBridge52 : q11EdgeS000G028082P01AtanSeries.hi = N3.frac (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50aecb97e1d6bbde
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanH0) - ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanP6) / (13 : Rat))) = q11EdgeS000G028082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanH0) + ((q11EdgeS000G028082P01AtanDown * q11EdgeS000G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P01AtanUp - q11EdgeS000G028082P01AtanDown)) = q11EdgeS000G028082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f8f3cea61eb18b4 : q11EdgeS000G028082P01AtanShifted.lo = N3.frac (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70e718120b95e329 : q11EdgeS000G028082P01AtanShifted.hi = N3.frac (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanShifted_exact : atanS q11EdgeS000G028082P01AtanReduced = q11EdgeS000G028082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P01AtanReduced q11EdgeS000G028082P01AtanRatio q11EdgeS000G028082P01AtanIndex q11EdgeS000G028082P01AtanSeries q11EdgeS000G028082P01AtanShifted
    q11EdgeS000G028082P01AtanIndex_exact q11EdgeS000G028082P01AtanRatio_exact q11EdgeS000G028082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P01AtanSeries.lo = N3.frac (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_009222b877daf14b
  have hBridge5 : q11EdgeS000G028082P01AtanSeries.hi = N3.frac (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50aecb97e1d6bbde
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P01AtanSeries.lo) = N3.frac (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P01AtanSeries.hi) = N3.frac (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P01AtanShifted.lo = N3.frac (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f8f3cea61eb18b4
  have hBridge17 : q11EdgeS000G028082P01AtanShifted.hi = N3.frac (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70e718120b95e329
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P01AtanSeries.lo) = q11EdgeS000G028082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P01AtanSeries.hi) = q11EdgeS000G028082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_efbaabc8f1b54354 : q11EdgeS000G028082P01AtanPositive.lo = N3.frac (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35b805bf6619105d : q11EdgeS000G028082P01AtanPositive.hi = N3.frac (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P01AtanPositive_exact : atanP q11EdgeS000G028082P01AtanMagnitude = q11EdgeS000G028082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P01AtanMagnitude q11EdgeS000G028082P01AtanReduced q11EdgeS000G028082P01AtanShifted q11EdgeS000G028082P01AtanPositive
    q11EdgeS000G028082P01AtanReduced_exact q11EdgeS000G028082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P01AtanMagnitude = N3.frac (5077872414827153071847) (125164009025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125164009025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125164009024999999999 rfl
  have hInt7 : (1 : Int) * 125164009025000000000 < (5077872414827153071847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4952708405802153071846 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P01AtanShifted.lo = N3.frac (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f8f3cea61eb18b4
  have hBridge24 : q11EdgeS000G028082P01AtanShifted.hi = N3.frac (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70e718120b95e329
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (544322197961226538188990786441404210421253007823685177036325584444157214414742636386327682304684320957362275933715239606910544574739043853018248542180047998163 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P01AtanShifted.hi) = N3.frac (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (544322197941138086263494266547252386452902863892903605321797334387331531294984605245452385721517124513856687778235602190686967682009608071639740865940646114093 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P01AtanShifted.lo) = N3.frac (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P01AtanPositive.lo = N3.frac (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efbaabc8f1b54354
  have hBridge46 : q11EdgeS000G028082P01AtanPositive.hi = N3.frac (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35b805bf6619105d
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P01AtanShifted.hi) = q11EdgeS000G028082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P01AtanShifted.lo) = q11EdgeS000G028082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P01AtanValue_exact : atanI q11EdgeS000G028082P01AtanArgument = q11EdgeS000G028082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P01AtanArgument q11EdgeS000G028082P01AtanMagnitude q11EdgeS000G028082P01AtanPositive q11EdgeS000G028082P01AtanValue
    q11EdgeS000G028082P01AtanMagnitude_exact q11EdgeS000G028082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P01AtanArgument = N3.frac (5077872414827153071847) (125164009025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125164009025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125164009024999999999 rfl
  have hInt7 : (0 : Int) * 125164009025000000000 ≤ (5077872414827153071847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077872414827153071847 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P01AtanPositive.lo = N3.frac (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efbaabc8f1b54354
  have hBridge10 : q11EdgeS000G028082P01AtanPositive.hi = N3.frac (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35b805bf6619105d
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1700012552155 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 255233688190176332929058274841865790940534270992317898805936679492597218750945069552623651212363107691722479629487622417053169386614176848673759326738637668587535535676850176 rfl
  have hInt13 : (651371391669391508159938321833572526797658643363541308769180061663550135884313797940262173587310738013195039104568594213198610813347590609318500813803594046224450879588937401 : Int) * 1099511627776 < ((1700012552155 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 166051683046057125741639239139846219949747560333424539600562919581375200846336545660853209669980757333596636617729358721833091530841273237289622174014053531412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P01AtanPositive.lo) = N3.frac (1700012552155) 1099511627776 := root129_rdn_cert (1700012552155 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1700012552157 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 255233690594572472579801118119753414254260247455359023532984713198561713165726540668651269529167699987090702310130993349716682356481343430486984705699216483696921888300204031 rfl
  have hInt17 : (651371391669774664975198902893057065977615489086426507078074224613071793997667364339655688650521740137638613368610891339385378988515435078103800261019338892404504298323169607 : Int) * 1099511627776 ≤ (1700012552157 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166051680641660986090896395861958596636021583870383414873514885875410706431555074544825591353176165038228413937085987789169578560974106655476396795053474716303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G028082P01AtanPositive.hi) = N3.frac (1700012552157) 1099511627776 := root129_rup_cert (1700012552157 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P01AtanValue.lo = N3.frac (1700012552155) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G028082P01AtanValue.hi = N3.frac (1700012552157) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700012552155 : Int) * 1099511627776 = (1700012552155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P01AtanPositive.lo) = q11EdgeS000G028082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700012552157 : Int) * 1099511627776 = (1700012552157 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P01AtanPositive.hi) = q11EdgeS000G028082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P01 : EV := ⟨⟨((-565778190823 : Rat) / 1099511627776), ((-141444547705 : Rat) / 274877906944)⟩, ⟨((1557848446745 : Rat) / 2199023255552), ((1557848446747 : Rat) / 2199023255552)⟩, ⟨((1700012552155 : Rat) / 1099511627776), ((1700012552157 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G028082P01AtU_exact : edge q11EdgeS000G028082P01U q11EdgeS000G028082Y = q11EdgeS000G028082P01 := by
  refine q11Edge082_exact q11EdgeS000G028082P01U q11EdgeS000G028082Y q11EdgeS000G028082P01LogArgument q11EdgeS000G028082P01AtanArgument q11EdgeS000G028082P01LogValue q11EdgeS000G028082P01AtanValue q11EdgeS000G028082P01
    q11EdgeS000G028082P01LogArgument_exact q11EdgeS000G028082P01AtanArgument_exact q11EdgeS000G028082P01LogValue_exact q11EdgeS000G028082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P01U = N3.frac (5077872414827153071847) (2501194945112046702500) := rfl
  have hBridge5 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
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
  have hInt17 : 0 < (2501194945112046702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501194945112046702499 rfl
  have hInt18 : (0 : Int) * 2501194945112046702500 ≤ (5077872414827153071847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077872414827153071847 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P01LogValue.lo = N3.frac (1557848446745) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082P01LogValue.hi = N3.frac (1557848446747) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1557848446745 : Int) * (2199023255552 : Int) = (1557848446745 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.lo) = N3.frac (1557848446745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1557848446747 : Int) * (2199023255552 : Int) = (1557848446747 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.hi) = N3.frac (1557848446747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P01AtanValue.lo = N3.frac (1700012552155) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G028082P01AtanValue.hi = N3.frac (1700012552157) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1557848446745 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641174808807 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.lo) - (1 : Rat)) = N3.frac (-641174808807) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5077872414827153071847 : Int) * (-641174808807 : Int) * (5500185850970498889145416417280000 : Int) = (-3255803874723139262793622959356529 : Int) * 2501194945112046702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3255803874723139262793622959356529) (5500185850970498889145416417280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (1700012552155 : Int) * (8594040392141404514289713152 : Int) = (664938707564192822496484375 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P01AtanValue.lo) = N3.frac (664938707564192822496484375) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3255803874723139262793622959356529 : Int) * 8594040392141404514289713152 + (664938707564192822496484375 : Int) * 5500185850970498889145416417280000) * (5500185850970498889145416417280000 : Int) = (-2830243101882055856395872959356529 : Int) * 5500185850970498889145416417280000 * 8594040392141404514289713152 := rfl
  have hBridge57 : ((q11EdgeS000G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P01AtanValue.lo)) = N3.frac (-2830243101882055856395872959356529) (5500185850970498889145416417280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1557848446747 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641174808805 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.hi) - (1 : Rat)) = N3.frac (-641174808805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5077872414827153071847 : Int) * (-641174808805 : Int) * (1100037170194099777829083283456000 : Int) = (-651160774942596703592793730642567 : Int) * 2501194945112046702500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.hi) - (1 : Rat))) = N3.frac (-651160774942596703592793730642567) (1100037170194099777829083283456000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (1700012552157 : Int) * (8594040392141404514289713152 : Int) = (664938707564975097552890625 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P01AtanValue.hi) = N3.frac (664938707564975097552890625) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1100037170194099777829083283456000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-651160774942596703592793730642567 : Int) * 8594040392141404514289713152 + (664938707564975097552890625 : Int) * 1100037170194099777829083283456000) * (1100037170194099777829083283456000 : Int) = (-566048620374279891106023730642567 : Int) * 1100037170194099777829083283456000 * 8594040392141404514289713152 := rfl
  have hBridge77 : ((q11EdgeS000G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P01AtanValue.hi)) = N3.frac (-566048620374279891106023730642567) (1100037170194099777829083283456000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500185850970498889145416417280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-565778190823 : Int) * 5500185850970498889145416417280000 ≤ (-2830243101882055856395872959356529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216916415244954941041344298090496 rfl
  have hInt80 : (-2830243101882055856395872959356529 : Int) * 1099511627776 < ((-565778190823 : Int)+1) * 5500185850970498889145416417280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5283269435725543948104072119189503 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P01AtanValue.lo))) = N3.frac (-565778190823) 1099511627776 := root129_rdn_cert (-565778190823 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1100037170194099777829083283456000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-565778190820 : Int)-1) * 1100037170194099777829083283456000 < (-566048620374279891106023730642567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186676275088609992976987752235007 rfl
  have hInt84 : (-566048620374279891106023730642567 : Int) * 1099511627776 ≤ (-565778190820 : Int) * 1100037170194099777829083283456000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 913360895105489784852095531220992 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P01AtanValue.hi))) = N3.frac (-565778190820) 1099511627776 := root129_rup_cert (-565778190820 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P01.g.lo = N3.frac (-565778190823) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-565778190823 : Int) * 1099511627776 = (-565778190823 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P01AtanValue.lo))) = q11EdgeS000G028082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P01.g.hi = N3.frac (-141444547705) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-565778190820 : Int) * 274877906944 = (-141444547705 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P01AtanValue.hi))) = q11EdgeS000G028082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P01.l.lo = N3.frac (1557848446745) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1557848446745 : Int) * 2199023255552 = (1557848446745 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.lo) = q11EdgeS000G028082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P01.l.hi = N3.frac (1557848446747) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1557848446747 : Int) * 2199023255552 = (1557848446747 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P01LogValue.hi) = q11EdgeS000G028082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P01.a.lo = N3.frac (1700012552155) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700012552155 : Int) * 1099511627776 = (1700012552155 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G028082P01AtanValue.lo = q11EdgeS000G028082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P01.a.hi = N3.frac (1700012552157) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700012552157 : Int) * 1099511627776 = (1700012552157 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G028082P01AtanValue.hi = q11EdgeS000G028082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P01_exact : edge (q11EdgeS000G028082X - pinnedEdge 1) q11EdgeS000G028082Y = q11EdgeS000G028082P01 := by
  rw [q11EdgeS000G028082P01U_exact]
  exact q11EdgeS000G028082P01AtU_exact

end Li2Lean.P0.Q11Data
end
