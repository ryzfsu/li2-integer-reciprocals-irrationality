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
def q11EdgeS000G028082P05U : Rat := ((3827274942271129720597 : Rat) / 2501194945112046702500)
def q11EdgeS000G028082P05LogArgument : Rat := ((14663699512891689616868855086139007286036409 : Rat) / 6255976153454054316806392188541123506250000)
def q11EdgeS000G028082P05AtanArgument : Rat := ((3827274942271129720597 : Rat) / 125164009025000000000)
theorem q11EdgeS000G028082P05U_exact : q11EdgeS000G028082X - pinnedEdge 5 = q11EdgeS000G028082P05U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (28 : Int) * 5002389890224093405000) * (2501194945112046702500 : Int) = (3827274942271129720597 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 5) = N3.frac (3827274942271129720597) (2501194945112046702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P05U = N3.frac (3827274942271129720597) (2501194945112046702500) := rfl
  have hInt9 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3827274942271129720597 : Int) * 2501194945112046702500 = (3827274942271129720597 : Int) * 2501194945112046702500 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 5) = q11EdgeS000G028082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P05LogArgument_exact : q11EdgeS000G028082P05U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P05LogArgument := by
  have hBridge1 : q11EdgeS000G028082P05U = N3.frac (3827274942271129720597) (2501194945112046702500) := rfl
  have hInt2 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3827274942271129720597 : Int) * (3827274942271129720597 : Int) * (6255976153454054316806392188541123506250000 : Int) = (14648033483736479335418230086139007286036409 : Int) * 2501194945112046702500 * 2501194945112046702500 := rfl
  have hBridge6 : (q11EdgeS000G028082P05U * q11EdgeS000G028082P05U) = N3.frac (14648033483736479335418230086139007286036409) (6255976153454054316806392188541123506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05U ^ 2) = (q11EdgeS000G028082P05U * q11EdgeS000G028082P05U) := pow_two q11EdgeS000G028082P05U
  have hBridge8 : (q11EdgeS000G028082P05U ^ 2) = N3.frac (14648033483736479335418230086139007286036409) (6255976153454054316806392188541123506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14648033483736479335418230086139007286036409 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 6255976153454054316806392188541123506250000) * (6255976153454054316806392188541123506250000 : Int) = (14663699512891689616868855086139007286036409 : Int) * 6255976153454054316806392188541123506250000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P05U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (14663699512891689616868855086139007286036409) (6255976153454054316806392188541123506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P05LogArgument = N3.frac (14663699512891689616868855086139007286036409) (6255976153454054316806392188541123506250000) := rfl
  have hInt23 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14663699512891689616868855086139007286036409 : Int) * 6255976153454054316806392188541123506250000 = (14663699512891689616868855086139007286036409 : Int) * 6255976153454054316806392188541123506250000 := rfl
  have hBridge26 : ((q11EdgeS000G028082P05U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P05AtanArgument_exact : q11EdgeS000G028082P05U / q11EdgeS000G028082Y = q11EdgeS000G028082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P05U = N3.frac (3827274942271129720597) (2501194945112046702500) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3827274942271129720597 : Int) * 1000477978044818681 * (125164009025000000000 : Int) = (3827274942271129720597 : Int) * 2501194945112046702500 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P05U / q11EdgeS000G028082Y) = N3.frac (3827274942271129720597) (125164009025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P05AtanArgument = N3.frac (3827274942271129720597) (125164009025000000000) := rfl
  have hInt10 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827274942271129720597 : Int) * 125164009025000000000 = (3827274942271129720597 : Int) * 125164009025000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P05U / q11EdgeS000G028082Y) = q11EdgeS000G028082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P05LogK : Int := 1
def q11EdgeS000G028082P05LogDown : Rat := ((1288600509749 : Rat) / 1099511627776)
def q11EdgeS000G028082P05LogUp : Rat := ((644300254875 : Rat) / 549755813888)
def q11EdgeS000G028082P05LogY : Rat := ((189088881973 : Rat) / 2388112137525)
theorem q11EdgeS000G028082P05LogK_exact : logRed q11EdgeS000G028082P05LogArgument = q11EdgeS000G028082P05LogK := by
  have hBridge1 : q11EdgeS000G028082P05LogArgument = N3.frac (14663699512891689616868855086139007286036409) (6255976153454054316806392188541123506250000) := rfl
  have hInt2 : (6255976153454054316806392188541123506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-559106491439232437585650612144858369405511 : Int) * 14663699512891689616868855086139007286036409 + (1310518036684883116754777901253596426198293 : Int) * 6255976153454054316806392188541123506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P05LogArgument.num = (14663699512891689616868855086139007286036409 : Int) ∧ q11EdgeS000G028082P05LogArgument.den = (6255976153454054316806392188541123506250000 : Nat) := N3.canonical hInt2 (-559106491439232437585650612144858369405511) (1310518036684883116754777901253596426198293) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14663699512891689616868855086139007286036409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14663699512891689616868855086139007286036409 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14663699512891689616868855086139007286036409 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6255976153454054316806392188541123506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6255976153454054316806392188541123506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6255976153454054316806392188541123506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12511952306908108633612784377082247012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14663699512891689616868855086139007286036409 : Int) * 1 * (12511952306908108633612784377082247012500000 : Int) = (14663699512891689616868855086139007286036409 : Int) * 6255976153454054316806392188541123506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P05LogArgument / pow2z (1 : Int)) = N3.frac (14663699512891689616868855086139007286036409) (12511952306908108633612784377082247012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12511952306908108633612784377082247012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12511952306908108633612784377082247012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14663699512891689616868855086139007286036409 : Int) * 3 ≤ (4 : Int) * 12511952306908108633612784377082247012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6056710688957365683844572249911966191890773 rfl
  have hBridge42 : (q11EdgeS000G028082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12511952306908108633612784377082247012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12511952306908108633612784377082247012499999 rfl
  have hInt45 : (2 : Int) * 12511952306908108633612784377082247012500000 ≤ (14663699512891689616868855086139007286036409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18967193924858851583380996504252527833109227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G028082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14663699512891689616868855086139007286036409 : Int) - (Nat.log2 6255976153454054316806392188541123506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G028082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G028082P05LogDown_exact : rdn (q11EdgeS000G028082P05LogArgument / pow2z q11EdgeS000G028082P05LogK) = q11EdgeS000G028082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogArgument = N3.frac (14663699512891689616868855086139007286036409) (6255976153454054316806392188541123506250000) := rfl
  have hInt10 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12511952306908108633612784377082247012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14663699512891689616868855086139007286036409 : Int) * 1 * (12511952306908108633612784377082247012500000 : Int) = (14663699512891689616868855086139007286036409 : Int) * 6255976153454054316806392188541123506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P05LogArgument / pow2z q11EdgeS000G028082P05LogK) = N3.frac (14663699512891689616868855086139007286036409) (12511952306908108633612784377082247012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12511952306908108633612784377082247012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288600509749 : Int) * 12511952306908108633612784377082247012500000 ≤ (14663699512891689616868855086139007286036409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714668051530820286749662472783719929196384 rfl
  have hInt18 : (14663699512891689616868855086139007286036409 : Int) * 1099511627776 < ((1288600509749 : Int)+1) * 12511952306908108633612784377082247012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11797284255377288346863121904298527083303615 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P05LogArgument / pow2z q11EdgeS000G028082P05LogK)) = N3.frac (1288600509749) 1099511627776 := root129_rdn_cert (1288600509749 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P05LogDown = N3.frac (1288600509749) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288600509749 : Int) * 1099511627776 = (1288600509749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P05LogArgument / pow2z q11EdgeS000G028082P05LogK)) = q11EdgeS000G028082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P05LogUp_exact : rup (q11EdgeS000G028082P05LogArgument / pow2z q11EdgeS000G028082P05LogK) = q11EdgeS000G028082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogArgument = N3.frac (14663699512891689616868855086139007286036409) (6255976153454054316806392188541123506250000) := rfl
  have hInt10 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12511952306908108633612784377082247012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14663699512891689616868855086139007286036409 : Int) * 1 * (12511952306908108633612784377082247012500000 : Int) = (14663699512891689616868855086139007286036409 : Int) * 6255976153454054316806392188541123506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P05LogArgument / pow2z q11EdgeS000G028082P05LogK) = N3.frac (14663699512891689616868855086139007286036409) (12511952306908108633612784377082247012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12511952306908108633612784377082247012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288600509750 : Int)-1) * 12511952306908108633612784377082247012500000 < (14663699512891689616868855086139007286036409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714668051530820286749662472783719929196383 rfl
  have hInt18 : (14663699512891689616868855086139007286036409 : Int) * 1099511627776 ≤ (1288600509750 : Int) * 12511952306908108633612784377082247012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11797284255377288346863121904298527083303616 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P05LogArgument / pow2z q11EdgeS000G028082P05LogK)) = N3.frac (1288600509750) 1099511627776 := root129_rup_cert (1288600509750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P05LogUp = N3.frac (644300254875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288600509750 : Int) * 549755813888 = (644300254875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P05LogArgument / pow2z q11EdgeS000G028082P05LogK)) = q11EdgeS000G028082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P05LogY_exact : logCoordinate q11EdgeS000G028082P05LogDown = q11EdgeS000G028082P05LogY := by
  have hBridge1 : q11EdgeS000G028082P05LogDown = N3.frac (1288600509749) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288600509749 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189088881973 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P05LogDown - (1 : Rat)) = N3.frac (189088881973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288600509749 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388112137525 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P05LogDown + (1 : Rat)) = N3.frac (2388112137525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189088881973 : Int) * 1099511627776 * (2388112137525 : Int) = (189088881973 : Int) * 1099511627776 * (2388112137525 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P05LogDown - (1 : Rat)) / (q11EdgeS000G028082P05LogDown + (1 : Rat))) = N3.frac (189088881973) (2388112137525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P05LogDown = ((q11EdgeS000G028082P05LogDown - (1 : Rat)) / (q11EdgeS000G028082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P05LogDown = N3.frac (189088881973) (2388112137525) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt23 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189088881973 : Int) * 2388112137525 = (189088881973 : Int) * 2388112137525 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P05LogDown = q11EdgeS000G028082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P05LogH0 : Rat := ((155176762270748436042542962397930363558703681369734238460643951892434889606192854783948091885145318287331286641408003970113556 : Rat) / 154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375)
def q11EdgeS000G028082P05LogH1 : Rat := ((9084977344509302923767127869012151958841963764251385038195765676934134965990213267020964845380474789 : Rat) / 27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375)
def q11EdgeS000G028082P05LogH2 : Rat := ((956484037657684933621166543811541402800928104352032173254856859418441402016 : Rat) / 4760995444360283390001274477363241062308939031527049542423718347255615234375)
def q11EdgeS000G028082P05LogH3 : Rat := ((119843269178254220059243572096982532536160022474029 : Rat) / 834811328934036892987991745315201575999613812109375)
def q11EdgeS000G028082P05LogH4 : Rat := ((2335395068255876361619868 : Rat) / 20911291798445489881460625)
def q11EdgeS000G028082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P05LogP1 : Rat := ((35754605285799124372729 : Rat) / 5703079581394224513125625)
def q11EdgeS000G028082P05LogP2 : Rat := ((1278391799143294684266735826308619517718907441 : Rat) / 32525116711715723103428249817475386077907031640625)
def q11EdgeS000G028082P05LogP3 : Rat := ((45708394178971096634988122249184064821805826202067474094732335576489 : Rat) / 185493329001050002207841862754411989440608014215339592561963052490478515625)
def q11EdgeS000G028082P05LogP4 : Rat := ((1634285592116829899434312184243958776882265961201021243218882118902413555935079902725168481 : Rat) / 1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625)
def q11EdgeS000G028082P05LogP5 : Rat := ((58433236270405758108420480973778379089410317793817413942720027372761727044408536633725361955589766685059966754649 : Rat) / 6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625)
def q11EdgeS000G028082P05LogP6 : Rat := ((2089257298420198831238875984901999601840110762411241039294895066048824191438060818608054622780106404308781170925147441348523475969567121 : Rat) / 34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625)
theorem q11EdgeS000G028082P05LogH6_exact : hsum (q11EdgeS000G028082P05LogY ^ 2) 6 0 = q11EdgeS000G028082P05LogH6 := by
  have hBridge1 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt2 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge6 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge8 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P05LogH5_exact : hsum (q11EdgeS000G028082P05LogY ^ 2) 5 1 = q11EdgeS000G028082P05LogH5 := by
  have hBridge1 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt2 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge6 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge8 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35754605285799124372729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5703079581394224513125625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH6)) = q11EdgeS000G028082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 5 0 q11EdgeS000G028082P05LogH6 q11EdgeS000G028082P05LogH5 q11EdgeS000G028082P05LogH6_exact hBridge32
theorem q11EdgeS000G028082P05LogH4_exact : hsum (q11EdgeS000G028082P05LogY ^ 2) 4 2 = q11EdgeS000G028082P05LogH4 := by
  have hBridge1 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt2 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge6 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge8 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogH4 = N3.frac (2335395068255876361619868) (20911291798445489881460625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62733875395336469644381875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35754605285799124372729 : Int) * (1 : Int) * (62733875395336469644381875 : Int) = (35754605285799124372729 : Int) * 5703079581394224513125625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH5) = N3.frac (35754605285799124372729) (62733875395336469644381875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62733875395336469644381875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20911291798445489881460625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62733875395336469644381875 + (35754605285799124372729 : Int) * 9) * (20911291798445489881460625 : Int) = (2335395068255876361619868 : Int) * 9 * 62733875395336469644381875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH5)) = N3.frac (2335395068255876361619868) (20911291798445489881460625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20911291798445489881460625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20911291798445489881460625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2335395068255876361619868 : Int) * 20911291798445489881460625 = (2335395068255876361619868 : Int) * 20911291798445489881460625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH5)) = q11EdgeS000G028082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 4 1 q11EdgeS000G028082P05LogH5 q11EdgeS000G028082P05LogH4 q11EdgeS000G028082P05LogH5_exact hBridge32
theorem q11EdgeS000G028082P05LogH3_exact : hsum (q11EdgeS000G028082P05LogY ^ 2) 3 3 = q11EdgeS000G028082P05LogH3 := by
  have hBridge1 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt2 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge6 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge8 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogH3 = N3.frac (119843269178254220059243572096982532536160022474029) (834811328934036892987991745315201575999613812109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P05LogH4 = N3.frac (2335395068255876361619868) (20911291798445489881460625) := rfl
  have hInt19 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20911291798445489881460625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119258761276290984712570249330743082285659116015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35754605285799124372729 : Int) * (2335395068255876361619868 : Int) * (119258761276290984712570249330743082285659116015625 : Int) = (83501128851890763810474680891350035785843779772 : Int) * 5703079581394224513125625 * 20911291798445489881460625 := rfl
  have hBridge23 : ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH4) = N3.frac (83501128851890763810474680891350035785843779772) (119258761276290984712570249330743082285659116015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119258761276290984712570249330743082285659116015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (834811328934036892987991745315201575999613812109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119258761276290984712570249330743082285659116015625 + (83501128851890763810474680891350035785843779772 : Int) * 7) * (834811328934036892987991745315201575999613812109375 : Int) = (119843269178254220059243572096982532536160022474029 : Int) * 7 * 119258761276290984712570249330743082285659116015625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH4)) = N3.frac (119843269178254220059243572096982532536160022474029) (834811328934036892987991745315201575999613812109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (834811328934036892987991745315201575999613812109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (834811328934036892987991745315201575999613812109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119843269178254220059243572096982532536160022474029 : Int) * 834811328934036892987991745315201575999613812109375 = (119843269178254220059243572096982532536160022474029 : Int) * 834811328934036892987991745315201575999613812109375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH4)) = q11EdgeS000G028082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 3 2 q11EdgeS000G028082P05LogH4 q11EdgeS000G028082P05LogH3 q11EdgeS000G028082P05LogH4_exact hBridge32
theorem q11EdgeS000G028082P05LogH2_exact : hsum (q11EdgeS000G028082P05LogY ^ 2) 2 4 = q11EdgeS000G028082P05LogH2 := by
  have hBridge1 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt2 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge6 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge8 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogH2 = N3.frac (956484037657684933621166543811541402800928104352032173254856859418441402016) (4760995444360283390001274477363241062308939031527049542423718347255615234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P05LogH3 = N3.frac (119843269178254220059243572096982532536160022474029) (834811328934036892987991745315201575999613812109375) := rfl
  have hInt19 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (834811328934036892987991745315201575999613812109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4760995444360283390001274477363241062308939031527049542423718347255615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35754605285799124372729 : Int) * (119843269178254220059243572096982532536160022474029 : Int) * (4760995444360283390001274477363241062308939031527049542423718347255615234375 : Int) = (4284948785628255620911648338893190339140298046622264770113189967318355141 : Int) * 5703079581394224513125625 * 834811328934036892987991745315201575999613812109375 := rfl
  have hBridge23 : ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH3) = N3.frac (4284948785628255620911648338893190339140298046622264770113189967318355141) (4760995444360283390001274477363241062308939031527049542423718347255615234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4760995444360283390001274477363241062308939031527049542423718347255615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4760995444360283390001274477363241062308939031527049542423718347255615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4760995444360283390001274477363241062308939031527049542423718347255615234375 + (4284948785628255620911648338893190339140298046622264770113189967318355141 : Int) * 5) * (4760995444360283390001274477363241062308939031527049542423718347255615234375 : Int) = (956484037657684933621166543811541402800928104352032173254856859418441402016 : Int) * 5 * 4760995444360283390001274477363241062308939031527049542423718347255615234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH3)) = N3.frac (956484037657684933621166543811541402800928104352032173254856859418441402016) (4760995444360283390001274477363241062308939031527049542423718347255615234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4760995444360283390001274477363241062308939031527049542423718347255615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4760995444360283390001274477363241062308939031527049542423718347255615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (956484037657684933621166543811541402800928104352032173254856859418441402016 : Int) * 4760995444360283390001274477363241062308939031527049542423718347255615234375 = (956484037657684933621166543811541402800928104352032173254856859418441402016 : Int) * 4760995444360283390001274477363241062308939031527049542423718347255615234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH3)) = q11EdgeS000G028082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 2 3 q11EdgeS000G028082P05LogH3 q11EdgeS000G028082P05LogH2 q11EdgeS000G028082P05LogH3_exact hBridge32
theorem q11EdgeS000G028082P05LogH1_exact : hsum (q11EdgeS000G028082P05LogY ^ 2) 1 5 = q11EdgeS000G028082P05LogH1 := by
  have hBridge1 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt2 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge6 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge8 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogH1 = N3.frac (9084977344509302923767127869012151958841963764251385038195765676934134965990213267020964845380474789) (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P05LogH2 = N3.frac (956484037657684933621166543811541402800928104352032173254856859418441402016) (4760995444360283390001274477363241062308939031527049542423718347255615234375) := rfl
  have hInt19 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4760995444360283390001274477363241062308939031527049542423718347255615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35754605285799124372729 : Int) * (956484037657684933621166543811541402800928104352032173254856859418441402016 : Int) * (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 : Int) = (34198709228617950455134734182235651001423016723074105437397485483129821117019528175680879316021664 : Int) * 5703079581394224513125625 * 4760995444360283390001274477363241062308939031527049542423718347255615234375 := rfl
  have hBridge23 : ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH2) = N3.frac (34198709228617950455134734182235651001423016723074105437397485483129821117019528175680879316021664) (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 + (34198709228617950455134734182235651001423016723074105437397485483129821117019528175680879316021664 : Int) * 3) * (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 : Int) = (9084977344509302923767127869012151958841963764251385038195765676934134965990213267020964845380474789 : Int) * 3 * 27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH2)) = N3.frac (9084977344509302923767127869012151958841963764251385038195765676934134965990213267020964845380474789) (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9084977344509302923767127869012151958841963764251385038195765676934134965990213267020964845380474789 : Int) * 27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 = (9084977344509302923767127869012151958841963764251385038195765676934134965990213267020964845380474789 : Int) * 27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH2)) = q11EdgeS000G028082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 1 4 q11EdgeS000G028082P05LogH2 q11EdgeS000G028082P05LogH1 q11EdgeS000G028082P05LogH2_exact hBridge32
theorem q11EdgeS000G028082P05LogH0_exact : hsum (q11EdgeS000G028082P05LogY ^ 2) 0 6 = q11EdgeS000G028082P05LogH0 := by
  have hBridge1 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt2 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge6 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge8 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P05LogH0 = N3.frac (155176762270748436042542962397930363558703681369734238460643951892434889606192854783948091885145318287331286641408003970113556) (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P05LogH1 = N3.frac (9084977344509302923767127869012151958841963764251385038195765676934134965990213267020964845380474789) (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375) := rfl
  have hInt19 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35754605285799124372729 : Int) * (9084977344509302923767127869012151958841963764251385038195765676934134965990213267020964845380474789 : Int) * (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 : Int) = (324829778983357614871478275045913127920828250496069078473594186040048471604380833203850060791800994041145692254103823629181 : Int) * 5703079581394224513125625 * 27152335905842054919935979404489748923521622242584932798275104574353015434619581216535851898193359375 := rfl
  have hBridge23 : ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH1) = N3.frac (324829778983357614871478275045913127920828250496069078473594186040048471604380833203850060791800994041145692254103823629181) (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 + (324829778983357614871478275045913127920828250496069078473594186040048471604380833203850060791800994041145692254103823629181 : Int) * 1) * (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 : Int) = (155176762270748436042542962397930363558703681369734238460643951892434889606192854783948091885145318287331286641408003970113556 : Int) * 1 * 154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH1)) = N3.frac (155176762270748436042542962397930363558703681369734238460643951892434889606192854783948091885145318287331286641408003970113556) (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155176762270748436042542962397930363558703681369734238460643951892434889606192854783948091885145318287331286641408003970113556 : Int) * 154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 = (155176762270748436042542962397930363558703681369734238460643951892434889606192854783948091885145318287331286641408003970113556 : Int) * 154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P05LogY ^ 2) * q11EdgeS000G028082P05LogH1)) = q11EdgeS000G028082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 0 5 q11EdgeS000G028082P05LogH1 q11EdgeS000G028082P05LogH0 q11EdgeS000G028082P05LogH1_exact hBridge32
theorem q11EdgeS000G028082P05LogP0_exact : (q11EdgeS000G028082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P05LogP0 := by
  have hBridge1 : q11EdgeS000G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P05LogP1_exact : (q11EdgeS000G028082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P05LogP1 := by
  have hBridge1 : q11EdgeS000G028082P05LogP1 = N3.frac (35754605285799124372729) (5703079581394224513125625) := rfl
  have hBridge2 : q11EdgeS000G028082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt4 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge8 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge10 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35754605285799124372729 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 1 * 5703079581394224513125625 := rfl
  have hBridge15 : (q11EdgeS000G028082P05LogP0 * (q11EdgeS000G028082P05LogY ^ 2)) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35754605285799124372729 : Int) * 5703079581394224513125625 = (35754605285799124372729 : Int) * 5703079581394224513125625 := rfl
  have hBridge19 : (q11EdgeS000G028082P05LogP0 * (q11EdgeS000G028082P05LogY ^ 2)) = q11EdgeS000G028082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 0 q11EdgeS000G028082P05LogP0 q11EdgeS000G028082P05LogP1 q11EdgeS000G028082P05LogP0_exact hBridge19
theorem q11EdgeS000G028082P05LogP2_exact : (q11EdgeS000G028082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P05LogP2 := by
  have hBridge1 : q11EdgeS000G028082P05LogP2 = N3.frac (1278391799143294684266735826308619517718907441) (32525116711715723103428249817475386077907031640625) := rfl
  have hBridge2 : q11EdgeS000G028082P05LogP1 = N3.frac (35754605285799124372729) (5703079581394224513125625) := rfl
  have hBridge3 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt4 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge8 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge10 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge9.trans hBridge8
  have hInt11 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32525116711715723103428249817475386077907031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35754605285799124372729 : Int) * (35754605285799124372729 : Int) * (32525116711715723103428249817475386077907031640625 : Int) = (1278391799143294684266735826308619517718907441 : Int) * 5703079581394224513125625 * 5703079581394224513125625 := rfl
  have hBridge15 : (q11EdgeS000G028082P05LogP1 * (q11EdgeS000G028082P05LogY ^ 2)) = N3.frac (1278391799143294684266735826308619517718907441) (32525116711715723103428249817475386077907031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32525116711715723103428249817475386077907031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32525116711715723103428249817475386077907031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1278391799143294684266735826308619517718907441 : Int) * 32525116711715723103428249817475386077907031640625 = (1278391799143294684266735826308619517718907441 : Int) * 32525116711715723103428249817475386077907031640625 := rfl
  have hBridge19 : (q11EdgeS000G028082P05LogP1 * (q11EdgeS000G028082P05LogY ^ 2)) = q11EdgeS000G028082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 1 q11EdgeS000G028082P05LogP1 q11EdgeS000G028082P05LogP2 q11EdgeS000G028082P05LogP1_exact hBridge19
theorem q11EdgeS000G028082P05LogP3_exact : (q11EdgeS000G028082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P05LogP3 := by
  have hBridge1 : q11EdgeS000G028082P05LogP3 = N3.frac (45708394178971096634988122249184064821805826202067474094732335576489) (185493329001050002207841862754411989440608014215339592561963052490478515625) := rfl
  have hBridge2 : q11EdgeS000G028082P05LogP2 = N3.frac (1278391799143294684266735826308619517718907441) (32525116711715723103428249817475386077907031640625) := rfl
  have hBridge3 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt4 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge8 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge10 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge9.trans hBridge8
  have hInt11 : (32525116711715723103428249817475386077907031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185493329001050002207841862754411989440608014215339592561963052490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1278391799143294684266735826308619517718907441 : Int) * (35754605285799124372729 : Int) * (185493329001050002207841862754411989440608014215339592561963052490478515625 : Int) = (45708394178971096634988122249184064821805826202067474094732335576489 : Int) * 32525116711715723103428249817475386077907031640625 * 5703079581394224513125625 := rfl
  have hBridge15 : (q11EdgeS000G028082P05LogP2 * (q11EdgeS000G028082P05LogY ^ 2)) = N3.frac (45708394178971096634988122249184064821805826202067474094732335576489) (185493329001050002207841862754411989440608014215339592561963052490478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185493329001050002207841862754411989440608014215339592561963052490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185493329001050002207841862754411989440608014215339592561963052490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45708394178971096634988122249184064821805826202067474094732335576489 : Int) * 185493329001050002207841862754411989440608014215339592561963052490478515625 = (45708394178971096634988122249184064821805826202067474094732335576489 : Int) * 185493329001050002207841862754411989440608014215339592561963052490478515625 := rfl
  have hBridge19 : (q11EdgeS000G028082P05LogP2 * (q11EdgeS000G028082P05LogY ^ 2)) = q11EdgeS000G028082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 2 q11EdgeS000G028082P05LogP2 q11EdgeS000G028082P05LogP3 q11EdgeS000G028082P05LogP2_exact hBridge19
theorem q11EdgeS000G028082P05LogP4_exact : (q11EdgeS000G028082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P05LogP4 := by
  have hBridge1 : q11EdgeS000G028082P05LogP4 = N3.frac (1634285592116829899434312184243958776882265961201021243218882118902413555935079902725168481) (1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625) := rfl
  have hBridge2 : q11EdgeS000G028082P05LogP3 = N3.frac (45708394178971096634988122249184064821805826202067474094732335576489) (185493329001050002207841862754411989440608014215339592561963052490478515625) := rfl
  have hBridge3 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt4 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge8 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge10 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge9.trans hBridge8
  have hInt11 : (185493329001050002207841862754411989440608014215339592561963052490478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45708394178971096634988122249184064821805826202067474094732335576489 : Int) * (35754605285799124372729 : Int) * (1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625 : Int) = (1634285592116829899434312184243958776882265961201021243218882118902413555935079902725168481 : Int) * 185493329001050002207841862754411989440608014215339592561963052490478515625 * 5703079581394224513125625 := rfl
  have hBridge15 : (q11EdgeS000G028082P05LogP3 * (q11EdgeS000G028082P05LogY ^ 2)) = N3.frac (1634285592116829899434312184243958776882265961201021243218882118902413555935079902725168481) (1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1634285592116829899434312184243958776882265961201021243218882118902413555935079902725168481 : Int) * 1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625 = (1634285592116829899434312184243958776882265961201021243218882118902413555935079902725168481 : Int) * 1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625 := rfl
  have hBridge19 : (q11EdgeS000G028082P05LogP3 * (q11EdgeS000G028082P05LogY ^ 2)) = q11EdgeS000G028082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 3 q11EdgeS000G028082P05LogP3 q11EdgeS000G028082P05LogP4 q11EdgeS000G028082P05LogP3_exact hBridge19
theorem q11EdgeS000G028082P05LogP5_exact : (q11EdgeS000G028082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P05LogP5 := by
  have hBridge1 : q11EdgeS000G028082P05LogP5 = N3.frac (58433236270405758108420480973778379089410317793817413942720027372761727044408536633725361955589766685059966754649) (6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625) := rfl
  have hBridge2 : q11EdgeS000G028082P05LogP4 = N3.frac (1634285592116829899434312184243958776882265961201021243218882118902413555935079902725168481) (1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625) := rfl
  have hBridge3 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt4 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge8 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge10 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge9.trans hBridge8
  have hInt11 : (1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1634285592116829899434312184243958776882265961201021243218882118902413555935079902725168481 : Int) * (35754605285799124372729 : Int) * (6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625 : Int) = (58433236270405758108420480973778379089410317793817413942720027372761727044408536633725361955589766685059966754649 : Int) * 1057883217110729412465038158616483724293050217243568810322406671728039562387775891553344879150390625 * 5703079581394224513125625 := rfl
  have hBridge15 : (q11EdgeS000G028082P05LogP4 * (q11EdgeS000G028082P05LogY ^ 2)) = N3.frac (58433236270405758108420480973778379089410317793817413942720027372761727044408536633725361955589766685059966754649) (6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58433236270405758108420480973778379089410317793817413942720027372761727044408536633725361955589766685059966754649 : Int) * 6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625 = (58433236270405758108420480973778379089410317793817413942720027372761727044408536633725361955589766685059966754649 : Int) * 6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625 := rfl
  have hBridge19 : (q11EdgeS000G028082P05LogP4 * (q11EdgeS000G028082P05LogY ^ 2)) = q11EdgeS000G028082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 4 q11EdgeS000G028082P05LogP4 q11EdgeS000G028082P05LogP5 q11EdgeS000G028082P05LogP4_exact hBridge19
theorem q11EdgeS000G028082P05LogP6_exact : (q11EdgeS000G028082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P05LogP6 := by
  have hBridge1 : q11EdgeS000G028082P05LogP6 = N3.frac (2089257298420198831238875984901999601840110762411241039294895066048824191438060818608054622780106404308781170925147441348523475969567121) (34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625) := rfl
  have hBridge2 : q11EdgeS000G028082P05LogP5 = N3.frac (58433236270405758108420480973778379089410317793817413942720027372761727044408536633725361955589766685059966754649) (6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625) := rfl
  have hBridge3 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hInt4 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge8 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge10 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge9.trans hBridge8
  have hInt11 : (6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58433236270405758108420480973778379089410317793817413942720027372761727044408536633725361955589766685059966754649 : Int) * (35754605285799124372729 : Int) * (34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625 : Int) = (2089257298420198831238875984901999601840110762411241039294895066048824191438060818608054622780106404308781170925147441348523475969567121 : Int) * 6033192175003834224454733147644848718082448822827461144759884066482915888360589894184840590559227946491823673343658447265625 * 5703079581394224513125625 := rfl
  have hBridge15 : (q11EdgeS000G028082P05LogP5 * (q11EdgeS000G028082P05LogY ^ 2)) = N3.frac (2089257298420198831238875984901999601840110762411241039294895066048824191438060818608054622780106404308781170925147441348523475969567121) (34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2089257298420198831238875984901999601840110762411241039294895066048824191438060818608054622780106404308781170925147441348523475969567121 : Int) * 34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625 = (2089257298420198831238875984901999601840110762411241039294895066048824191438060818608054622780106404308781170925147441348523475969567121 : Int) * 34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625 := rfl
  have hBridge19 : (q11EdgeS000G028082P05LogP5 * (q11EdgeS000G028082P05LogY ^ 2)) = q11EdgeS000G028082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05LogY ^ 2) 5 q11EdgeS000G028082P05LogP5 q11EdgeS000G028082P05LogP6 q11EdgeS000G028082P05LogP5_exact hBridge19
def q11EdgeS000G028082P05LogPositive : QI := ⟨((936605596201 : Rat) / 1099511627776), ((936605596203 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P05LogPositive_exact : logPos q11EdgeS000G028082P05LogArgument q11EdgeS000G028082P05LogK = q11EdgeS000G028082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P05LogArgument q11EdgeS000G028082P05LogK q11EdgeS000G028082P05LogDown q11EdgeS000G028082P05LogUp q11EdgeS000G028082P05LogY q11EdgeS000G028082P05LogH0 q11EdgeS000G028082P05LogP6 q11EdgeS000G028082P05LogPositive
    q11EdgeS000G028082P05LogDown_exact q11EdgeS000G028082P05LogUp_exact q11EdgeS000G028082P05LogY_exact q11EdgeS000G028082P05LogH0_exact q11EdgeS000G028082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P05LogDown = N3.frac (1288600509749) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082P05LogUp = N3.frac (644300254875) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082P05LogY = N3.frac (189088881973) (2388112137525) := rfl
  have hBridge7 : q11EdgeS000G028082P05LogH0 = N3.frac (155176762270748436042542962397930363558703681369734238460643951892434889606192854783948091885145318287331286641408003970113556) (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375) := rfl
  have hBridge8 : q11EdgeS000G028082P05LogP6 = N3.frac (2089257298420198831238875984901999601840110762411241039294895066048824191438060818608054622780106404308781170925147441348523475969567121) (34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288600509749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288600509748 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388112137525 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388112137524 rfl
  have hInt15 : (0 : Int) * 2388112137525 ≤ (189088881973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189088881973 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G028082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189088881973 : Int) * (155176762270748436042542962397930363558703681369734238460643951892434889606192854783948091885145318287331286641408003970113556 : Int) * (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 : Int) = (29342200485965830493222745423644031574424700663402276390661741424964910832332685168117889161428802161586704160887429637242317609891325988 : Int) * 2388112137525 * 154851932491765078427671484122884450430782853119238169382170357706394841134588473950744241824353517293290140949153900146484375 := rfl
  have hBridge21 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0) = N3.frac (29342200485965830493222745423644031574424700663402276390661741424964910832332685168117889161428802161586704160887429637242317609891325988) (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (29342200485965830493222745423644031574424700663402276390661741424964910832332685168117889161428802161586704160887429637242317609891325988 : Int) * (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 : Int) = (58684400971931660986445490847288063148849401326804552781323482849929821664665370336235778322857604323173408321774859274484635219782651976 : Int) * 1 * 369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) = N3.frac (58684400971931660986445490847288063148849401326804552781323482849929821664665370336235778322857604323173408321774859274484635219782651976) (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82169625350834472452066033213220963389942458708664793231324542041164004122618903123382202486022433822572740966338093936666915081908732604699583351612091064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189088881973 : Int) * (2089257298420198831238875984901999601840110762411241039294895066048824191438060818608054622780106404308781170925147441348523475969567121 : Int) * (82169625350834472452066033213220963389942458708664793231324542041164004122618903123382202486022433822572740966338093936666915081908732604699583351612091064453125 : Int) = (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733 : Int) * 2388112137525 * 34407775103891777809980976560390451504052412790462392141986666753673051692605903365401347239661353692014894808949364743322561402678549289703369140625 := rfl
  have hBridge31 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) = N3.frac (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733) (82169625350834472452066033213220963389942458708664793231324542041164004122618903123382202486022433822572740966338093936666915081908732604699583351612091064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388112137525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189088881973 : Int) * (189088881973 : Int) * (5703079581394224513125625 : Int) = (35754605285799124372729 : Int) * 2388112137525 * 2388112137525 := rfl
  have hBridge36 : (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) = N3.frac (35754605285799124372729) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G028082P05LogY ^ 2) = (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogY) := pow_two q11EdgeS000G028082P05LogY
  have hBridge38 : (q11EdgeS000G028082P05LogY ^ 2) = N3.frac (35754605285799124372729) (5703079581394224513125625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5703079581394224513125625 - (35754605285799124372729 : Int) * 1) * (5703079581394224513125625 : Int) = (5667324976108425388752896 : Int) * 1 * 5703079581394224513125625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2)) = N3.frac (5667324976108425388752896) (5703079581394224513125625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82169625350834472452066033213220963389942458708664793231324542041164004122618903123382202486022433822572740966338093936666915081908732604699583351612091064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5703079581394224513125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81654475162419453888081487447339780767247236171924520640491135514677595760724391561722330309532523103039476106347421571718326777746544394240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5667324976108425388752896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733 : Int) * 5703079581394224513125625 * (81654475162419453888081487447339780767247236171924520640491135514677595760724391561722330309532523103039476106347421571718326777746544394240000000000000000000000 : Int) = (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733 : Int) * 82169625350834472452066033213220963389942458708664793231324542041164004122618903123382202486022433822572740966338093936666915081908732604699583351612091064453125 * (5667324976108425388752896 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))) = N3.frac (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733) (81654475162419453888081487447339780767247236171924520640491135514677595760724391561722330309532523103039476106347421571718326777746544394240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81654475162419453888081487447339780767247236171924520640491135514677595760724391561722330309532523103039476106347421571718326777746544394240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733 : Int) * (40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000 : Int) = (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733 : Int) * 1 * 81654475162419453888081487447339780767247236171924520640491135514677595760724391561722330309532523103039476106347421571718326777746544394240000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2)))) = N3.frac (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733) (40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G028082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G028082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G028082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G028082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644300254875 : Int) * 1099511627776 - (1288600509749 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G028082P05LogUp - q11EdgeS000G028082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288600509749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288600509749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288600509749 : Int) = (1 : Int) * 1099511627776 * (1288600509749 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G028082P05LogUp - q11EdgeS000G028082P05LogDown) / q11EdgeS000G028082P05LogDown) = N3.frac (1) (1288600509749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((58684400971931660986445490847288063148849401326804552781323482849929821664665370336235778322857604323173408321774859274484635219782651976 : Int) * 40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000 - (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733 : Int) * 369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875) * (449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 : Int) = (71267908143464909304854704153347601133002582585559605285265461909111038990994486702140562011005228068281852407088028387524368044897812992256512238444429103376329 : Int) * 369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 * 40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) = N3.frac (71267908143464909304854704153347601133002582585559605285265461909111038990994486702140562011005228068281852407088028387524368044897812992256512238444429103376329) (449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G028082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((71267908143464909304854704153347601133002582585559605285265461909111038990994486702140562011005228068281852407088028387524368044897812992256512238444429103376329 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000) * (449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 : Int) = (382560038957597106703575520049517659581155214913929323133655622843843137020352885395171090704932910899995558196503325200855430359839859192765395225638269082445769 : Int) * 449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) + ((q11EdgeS000G028082P05LogK : Rat) * L2.lo)) = N3.frac (382560038957597106703575520049517659581155214913929323133655622843843137020352885395171090704932910899995558196503325200855430359839859192765395225638269082445769) (449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((58684400971931660986445490847288063148849401326804552781323482849929821664665370336235778322857604323173408321774859274484635219782651976 : Int) * 40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000 + (395055326712205816159320366478318332684037697570826201767686268285526156990258639269774202714004577016724541476549943754773895505429179082670409733 : Int) * 369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875) * (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Int) = (14253581628694720104408474536260621236213021117775730822922404017109985617779353655518869540213832620148312101556479265487370428732083603591526336076849570478091 : Int) * 369803779502786100904055814057190684686841746421701978382822861565912440423554876737739612907742383784531170842092452819011211395263671875 * 40827237581209726944040743723669890383623618085962260320245567757338797880362195780861165154766261551519738053173710785859163388873272197120000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) = N3.frac (14253581628694720104408474536260621236213021117775730822922404017109985617779353655518869540213832620148312101556479265487370428732083603591526336076849570478091) (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288600509749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14253581628694720104408474536260621236213021117775730822922404017109985617779353655518869540213832620148312101556479265487370428732083603591526336076849570478091 : Int) * 1288600509749 + (1 : Int) * 89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000) * (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Int) = (14253581628764423571075701735643278366495486005629042821565255931210109696967616974779119502284868354737859753369312929756216180981840545927526336076849570478091 : Int) * 89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 * 1288600509749 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) + ((q11EdgeS000G028082P05LogUp - q11EdgeS000G028082P05LogDown) / q11EdgeS000G028082P05LogDown)) = N3.frac (14253581628764423571075701735643278366495486005629042821565255931210109696967616974779119502284868354737859753369312929756216180981840545927526336076849570478091) (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G028082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14253581628764423571075701735643278366495486005629042821565255931210109696967616974779119502284868354737859753369312929756216180981840545927526336076849570478091 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000) * (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Int) = (76512007791590863050909684837555951455402902107495060150087260077945646275543836962451370596407201751798495474592858067835772067687231949758193092971138765125643 : Int) * 89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) + ((q11EdgeS000G028082P05LogUp - q11EdgeS000G028082P05LogDown) / q11EdgeS000G028082P05LogDown)) + ((q11EdgeS000G028082P05LogK : Rat) * L2.hi)) = N3.frac (76512007791590863050909684837555951455402902107495060150087260077945646275543836962451370596407201751798495474592858067835772067687231949758193092971138765125643) (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936605596201 : Int) * 449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 ≤ (382560038957597106703575520049517659581155214913929323133655622843843137020352885395171090704932910899995558196503325200855430359839859192765395225638269082445769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440664981555641636214734746606543058464039558582770101458577744116443522078401266136938966656566437773895224088410758194583125733434320873192047399041420434079744 rfl
  have hInt114 : (382560038957597106703575520049517659581155214913929323133655622843843137020352885395171090704932910899995558196503325200855430359839859192765395225638269082445769 : Int) * 1099511627776 < ((936605596201 : Int)+1) * 449099613393306996384448180960368794219859798945584863522701245330726776683984153589472816702428877066717118584910818644450797277605994168320000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8434631837665360169713434353825735755820240362814762064123501214283254605582887452533850045862439292821894496500060449867671544171673295127952600958579565920255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) + ((q11EdgeS000G028082P05LogK : Rat) * L2.lo))) = N3.frac (936605596201) 1099511627776 := root129_rdn_cert (936605596201 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936605596203 : Int)-1) * 89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 < (76512007791590863050909684837555951455402902107495060150087260077945646275543836962451370596407201751798495474592858067835772067687231949758193092971138765125643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76864064699611747472170433388953474070002104448193827839233905261777854751956708007773930134412138197376653533096686975221518476647389101088887831670276088659967 rfl
  have hInt118 : (76512007791590863050909684837555951455402902107495060150087260077945646275543836962451370596407201751798495474592858067835772067687231949758193092971138765125643 : Int) * 1099511627776 ≤ (936605596203 : Int) * 89819922678661399276889636192073758843971959789116972704540249066145355336796830717894563340485775413343423716982163728890159455521198833664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12955857979049651804719202803120284773969855340923144865306343804367500584840122710120633206073637215966770183885476753668640978873809732575112168329723911340032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) + ((q11EdgeS000G028082P05LogUp - q11EdgeS000G028082P05LogDown) / q11EdgeS000G028082P05LogDown)) + ((q11EdgeS000G028082P05LogK : Rat) * L2.hi))) = N3.frac (936605596203) 1099511627776 := root129_rup_cert (936605596203 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G028082P05LogPositive.lo = N3.frac (936605596201) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G028082P05LogPositive.hi = N3.frac (936605596203) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936605596201 : Int) * 1099511627776 = (936605596201 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) + ((q11EdgeS000G028082P05LogK : Rat) * L2.lo))) = q11EdgeS000G028082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936605596203 : Int) * 1099511627776 = (936605596203 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G028082P05LogY * q11EdgeS000G028082P05LogP6) / ((1 : Rat) - (q11EdgeS000G028082P05LogY ^ 2))))) + ((q11EdgeS000G028082P05LogUp - q11EdgeS000G028082P05LogDown) / q11EdgeS000G028082P05LogDown)) + ((q11EdgeS000G028082P05LogK : Rat) * L2.hi))) = q11EdgeS000G028082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G028082P05LogValue : QI := ⟨((936605596201 : Rat) / 1099511627776), ((936605596203 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P05LogValue_exact : logI q11EdgeS000G028082P05LogArgument = q11EdgeS000G028082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P05LogArgument q11EdgeS000G028082P05LogK q11EdgeS000G028082P05LogPositive q11EdgeS000G028082P05LogValue q11EdgeS000G028082P05LogK_exact q11EdgeS000G028082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P05LogArgument = N3.frac (14663699512891689616868855086139007286036409) (6255976153454054316806392188541123506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6255976153454054316806392188541123506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6255976153454054316806392188541123506249999 rfl
  have hInt7 : (0 : Int) * 6255976153454054316806392188541123506250000 < (14663699512891689616868855086139007286036409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14663699512891689616868855086139007286036408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P05LogPositive.lo = N3.frac (936605596201) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082P05LogPositive.hi = N3.frac (936605596203) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082P05LogValue.lo = N3.frac (936605596201) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082P05LogValue.hi = N3.frac (936605596203) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936605596201 : Int) * 1099511627776 = (936605596201 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082P05LogPositive.lo = q11EdgeS000G028082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936605596203 : Int) * 1099511627776 = (936605596203 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082P05LogPositive.hi = q11EdgeS000G028082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P05AtanMagnitude : Rat := ((3827274942271129720597 : Rat) / 125164009025000000000)
def q11EdgeS000G028082P05AtanReduced : Rat := ((125164009025000000000 : Rat) / 3827274942271129720597)
def q11EdgeS000G028082P05AtanRatio : Rat := ((125164009025000000000 : Rat) / 3827274942271129720597)
def q11EdgeS000G028082P05AtanDown : Rat := ((8989377911 : Rat) / 274877906944)
def q11EdgeS000G028082P05AtanUp : Rat := ((35957511645 : Rat) / 1099511627776)
def q11EdgeS000G028082P05AtanIndex : Nat := 0
theorem q11EdgeS000G028082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P05AtanArgument = q11EdgeS000G028082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P05AtanArgument = N3.frac (3827274942271129720597) (125164009025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125164009025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125164009024999999999 rfl
  have hInt5 : (0 : Int) * 125164009025000000000 ≤ (3827274942271129720597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827274942271129720597 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P05AtanMagnitude = N3.frac (3827274942271129720597) (125164009025000000000) := rfl
  have hInt8 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827274942271129720597 : Int) * 125164009025000000000 = (3827274942271129720597 : Int) * 125164009025000000000 := rfl
  have hBridge11 : q11EdgeS000G028082P05AtanArgument = q11EdgeS000G028082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P05AtanMagnitude = q11EdgeS000G028082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P05AtanMagnitude = N3.frac (3827274942271129720597) (125164009025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125164009025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125164009024999999999 rfl
  have hInt5 : (1 : Int) * 125164009025000000000 < (3827274942271129720597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3702110933246129720596 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125164009025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125164009025000000000 * (3827274942271129720597 : Int) = (125164009025000000000 : Int) * 1 * (3827274942271129720597 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P05AtanMagnitude) = N3.frac (125164009025000000000) (3827274942271129720597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P05AtanReduced = N3.frac (125164009025000000000) (3827274942271129720597) := rfl
  have hInt14 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125164009025000000000 : Int) * 3827274942271129720597 = (125164009025000000000 : Int) * 3827274942271129720597 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P05AtanMagnitude) = q11EdgeS000G028082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P05AtanIndex_exact : atIdx q11EdgeS000G028082P05AtanReduced = q11EdgeS000G028082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P05AtanReduced = N3.frac (125164009025000000000) (3827274942271129720597) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3827274942271129720597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827274942271129720596 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (125164009025000000000 : Int) * 8 < (1 : Int) * 3827274942271129720597 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2825962870071129720596 rfl
  have hBridge13 : q11EdgeS000G028082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P05AtanIndex]
theorem q11EdgeS000G028082P05AtanRatio_exact : (q11EdgeS000G028082P05AtanReduced - (q11EdgeS000G028082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P05AtanReduced * ((q11EdgeS000G028082P05AtanIndex : Rat) / 4)) = q11EdgeS000G028082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P05AtanReduced = N3.frac (125164009025000000000) (3827274942271129720597) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125164009025000000000 : Int) * 1 - (0 : Int) * 3827274942271129720597) * (3827274942271129720597 : Int) = (125164009025000000000 : Int) * 3827274942271129720597 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P05AtanReduced - ((q11EdgeS000G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (125164009025000000000) (3827274942271129720597) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125164009025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827274942271129720597 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P05AtanReduced * ((q11EdgeS000G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P05AtanReduced * ((q11EdgeS000G028082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (125164009025000000000 : Int) * 1 * (3827274942271129720597 : Int) = (125164009025000000000 : Int) * 3827274942271129720597 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P05AtanReduced - ((q11EdgeS000G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P05AtanReduced * ((q11EdgeS000G028082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (125164009025000000000) (3827274942271129720597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P05AtanRatio = N3.frac (125164009025000000000) (3827274942271129720597) := rfl
  have hInt35 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3827274942271129720597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (125164009025000000000 : Int) * 3827274942271129720597 = (125164009025000000000 : Int) * 3827274942271129720597 := rfl
  have hBridge38 : ((q11EdgeS000G028082P05AtanReduced - ((q11EdgeS000G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P05AtanReduced * ((q11EdgeS000G028082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P05AtanDown_exact : rdn q11EdgeS000G028082P05AtanRatio = q11EdgeS000G028082P05AtanDown := by
  have hBridge1 : q11EdgeS000G028082P05AtanRatio = N3.frac (125164009025000000000) (3827274942271129720597) := rfl
  have hInt2 : 0 < (3827274942271129720597 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35957511644 : Int) * 3827274942271129720597 ≤ (125164009025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544129944998905868532 rfl
  have hInt4 : (125164009025000000000 : Int) * 1099511627776 < ((35957511644 : Int)+1) * 3827274942271129720597 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3283144997272223852064 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P05AtanRatio) = N3.frac (35957511644) 1099511627776 := root129_rdn_cert (35957511644 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35957511644 : Int) * 274877906944 = (8989377911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P05AtanRatio) = q11EdgeS000G028082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P05AtanUp_exact : rup q11EdgeS000G028082P05AtanRatio = q11EdgeS000G028082P05AtanUp := by
  have hBridge1 : q11EdgeS000G028082P05AtanRatio = N3.frac (125164009025000000000) (3827274942271129720597) := rfl
  have hInt2 : 0 < (3827274942271129720597 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35957511645 : Int)-1) * 3827274942271129720597 < (125164009025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544129944998905868531 rfl
  have hInt4 : (125164009025000000000 : Int) * 1099511627776 ≤ (35957511645 : Int) * 3827274942271129720597 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3283144997272223852065 rfl
  have hBridge5 : (rup q11EdgeS000G028082P05AtanRatio) = N3.frac (35957511645) 1099511627776 := root129_rup_cert (35957511645 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P05AtanUp = N3.frac (35957511645) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35957511645 : Int) * 1099511627776 = (35957511645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P05AtanRatio) = q11EdgeS000G028082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P05AtanH0 : Rat := ((8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G028082P05AtanH1 : Rat := ((37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G028082P05AtanH2 : Rat := ((298703716448882693962033537701817605567233316425292666140526259435254133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G028082P05AtanH3 : Rat := ((564720355033299403186140312513054175611090236575 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G028082P05AtanH4 : Rat := ((830409220748016585095207 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G028082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P05AtanP1 : Rat := ((80808915226774723921 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G028082P05AtanP2 : Rat := ((6530080780128063830387886839445769614241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G028082P05AtanP3 : Rat := ((527688744185359665279759142798870652224687415435873444958961 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G028082P05AtanP4 : Rat := ((42641954994997942714874639934813149469208833644369878260439092297378569950006081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G028082P05AtanP5 : Rat := ((3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G028082P05AtanP6 : Rat := ((278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G028082P05AtanH6_exact : hsum (-q11EdgeS000G028082P05AtanDown ^ 2) 6 0 = q11EdgeS000G028082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge8 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (-80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P05AtanH5_exact : hsum (-q11EdgeS000G028082P05AtanDown ^ 2) 5 1 = q11EdgeS000G028082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge8 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (-80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-80808915226774723921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH6)) = q11EdgeS000G028082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P05AtanDown ^ 2) 5 0 q11EdgeS000G028082P05AtanH6 q11EdgeS000G028082P05AtanH5 q11EdgeS000G028082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ca19d5fb96b8af89 : q11EdgeS000G028082P05AtanH4 = N3.frac (830409220748016585095207) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanH4_exact : hsum (-q11EdgeS000G028082P05AtanDown ^ 2) 4 2 = q11EdgeS000G028082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge8 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (-80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P05AtanH4 = N3.frac (830409220748016585095207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca19d5fb96b8af89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-80808915226774723921 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-80808915226774723921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH5) = N3.frac (-80808915226774723921) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-80808915226774723921 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830409220748016585095207 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH5)) = N3.frac (830409220748016585095207) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830409220748016585095207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830409220748016585095207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH5)) = q11EdgeS000G028082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P05AtanDown ^ 2) 4 1 q11EdgeS000G028082P05AtanH5 q11EdgeS000G028082P05AtanH4 q11EdgeS000G028082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c1e826a3bfd2ff9a : q11EdgeS000G028082P05AtanH3 = N3.frac (564720355033299403186140312513054175611090236575) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanH3_exact : hsum (-q11EdgeS000G028082P05AtanDown ^ 2) 3 3 = q11EdgeS000G028082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge8 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (-80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P05AtanH3 = N3.frac (564720355033299403186140312513054175611090236575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c1e826a3bfd2ff9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P05AtanH4 = N3.frac (830409220748016585095207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca19d5fb96b8af89
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-80808915226774723921 : Int) * (830409220748016585095207 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-67104468322958530420133055563699770925346647 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH4) = N3.frac (-67104468322958530420133055563699770925346647) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-67104468322958530420133055563699770925346647 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564720355033299403186140312513054175611090236575 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH4)) = N3.frac (564720355033299403186140312513054175611090236575) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564720355033299403186140312513054175611090236575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564720355033299403186140312513054175611090236575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH4)) = q11EdgeS000G028082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P05AtanDown ^ 2) 3 2 q11EdgeS000G028082P05AtanH4 q11EdgeS000G028082P05AtanH3 q11EdgeS000G028082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec9554d2dafad9fd : q11EdgeS000G028082P05AtanH2 = N3.frac (298703716448882693962033537701817605567233316425292666140526259435254133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanH2_exact : hsum (-q11EdgeS000G028082P05AtanDown ^ 2) 2 4 = q11EdgeS000G028082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge8 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (-80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P05AtanH2 = N3.frac (298703716448882693962033537701817605567233316425292666140526259435254133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ec9554d2dafad9fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P05AtanH3 = N3.frac (564720355033299403186140312513054175611090236575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c1e826a3bfd2ff9a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-80808915226774723921 : Int) * (564720355033299403186140312513054175611090236575 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-45634439296720016246865116611211868411068186367440305990114201610575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH3) = N3.frac (-45634439296720016246865116611211868411068186367440305990114201610575) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-45634439296720016246865116611211868411068186367440305990114201610575 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298703716448882693962033537701817605567233316425292666140526259435254133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH3)) = N3.frac (298703716448882693962033537701817605567233316425292666140526259435254133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298703716448882693962033537701817605567233316425292666140526259435254133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298703716448882693962033537701817605567233316425292666140526259435254133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH3)) = q11EdgeS000G028082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P05AtanDown ^ 2) 2 3 q11EdgeS000G028082P05AtanH3 q11EdgeS000G028082P05AtanH2 q11EdgeS000G028082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9b85ee6ab925f72f : q11EdgeS000G028082P05AtanH1 = N3.frac (37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanH1_exact : hsum (-q11EdgeS000G028082P05AtanDown ^ 2) 1 5 = q11EdgeS000G028082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge8 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (-80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P05AtanH1 = N3.frac (37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9b85ee6ab925f72f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P05AtanH2 = N3.frac (298703716448882693962033537701817605567233316425292666140526259435254133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ec9554d2dafad9fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-80808915226774723921 : Int) * (298703716448882693962033537701817605567233316425292666140526259435254133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-24137923300440316293221020807450363401858716174586186844412143539615266310076272385549215493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH2) = N3.frac (-24137923300440316293221020807450363401858716174586186844412143539615266310076272385549215493) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-24137923300440316293221020807450363401858716174586186844412143539615266310076272385549215493 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH2)) = N3.frac (37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH2)) = q11EdgeS000G028082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P05AtanDown ^ 2) 1 4 q11EdgeS000G028082P05AtanH2 q11EdgeS000G028082P05AtanH1 q11EdgeS000G028082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f27fd7868a139f94 : q11EdgeS000G028082P05AtanH0 = N3.frac (8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanH0_exact : hsum (-q11EdgeS000G028082P05AtanDown ^ 2) 0 6 = q11EdgeS000G028082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge8 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (-80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P05AtanH0 = N3.frac (8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f27fd7868a139f94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P05AtanH1 = N3.frac (37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9b85ee6ab925f72f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-80808915226774723921 : Int) * (37620286919360862557947655300997858052829277198771915724911463360529351153316386057883634292987 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3040054576473573976738741848018640721826207986409703811899015253991706378105646305269290075315086271441254951442027 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH1) = N3.frac (-3040054576473573976738741848018640721826207986409703811899015253991706378105646305269290075315086271441254951442027) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3040054576473573976738741848018640721826207986409703811899015253991706378105646305269290075315086271441254951442027 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH1)) = N3.frac (8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P05AtanDown ^ 2)) * q11EdgeS000G028082P05AtanH1)) = q11EdgeS000G028082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P05AtanDown ^ 2) 0 5 q11EdgeS000G028082P05AtanH1 q11EdgeS000G028082P05AtanH0 q11EdgeS000G028082P05AtanH1_exact hBridge33
theorem q11EdgeS000G028082P05AtanP0_exact : (q11EdgeS000G028082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4de885cba15b383d : q11EdgeS000G028082P05AtanP1 = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanP1_exact : (q11EdgeS000G028082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P05AtanP1 = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4de885cba15b383d
  have hBridge2 : q11EdgeS000G028082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge10 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (80808915226774723921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P05AtanP0 * (q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80808915226774723921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (80808915226774723921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P05AtanP0 * (q11EdgeS000G028082P05AtanDown ^ 2)) = q11EdgeS000G028082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05AtanDown ^ 2) 0 q11EdgeS000G028082P05AtanP0 q11EdgeS000G028082P05AtanP1 q11EdgeS000G028082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24b310b6c259c183 : q11EdgeS000G028082P05AtanP2 = N3.frac (6530080780128063830387886839445769614241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanP2_exact : (q11EdgeS000G028082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P05AtanP2 = N3.frac (6530080780128063830387886839445769614241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_24b310b6c259c183
  have hBridge2 : q11EdgeS000G028082P05AtanP1 = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4de885cba15b383d
  have hBridge3 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge10 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80808915226774723921 : Int) * (80808915226774723921 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6530080780128063830387886839445769614241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P05AtanP1 * (q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (6530080780128063830387886839445769614241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6530080780128063830387886839445769614241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6530080780128063830387886839445769614241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P05AtanP1 * (q11EdgeS000G028082P05AtanDown ^ 2)) = q11EdgeS000G028082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05AtanDown ^ 2) 1 q11EdgeS000G028082P05AtanP1 q11EdgeS000G028082P05AtanP2 q11EdgeS000G028082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51ae9cfab8ff3b24 : q11EdgeS000G028082P05AtanP3 = N3.frac (527688744185359665279759142798870652224687415435873444958961) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanP3_exact : (q11EdgeS000G028082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P05AtanP3 = N3.frac (527688744185359665279759142798870652224687415435873444958961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_51ae9cfab8ff3b24
  have hBridge2 : q11EdgeS000G028082P05AtanP2 = N3.frac (6530080780128063830387886839445769614241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_24b310b6c259c183
  have hBridge3 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge10 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6530080780128063830387886839445769614241 : Int) * (80808915226774723921 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (527688744185359665279759142798870652224687415435873444958961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P05AtanP2 * (q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (527688744185359665279759142798870652224687415435873444958961) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527688744185359665279759142798870652224687415435873444958961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (527688744185359665279759142798870652224687415435873444958961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P05AtanP2 * (q11EdgeS000G028082P05AtanDown ^ 2)) = q11EdgeS000G028082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05AtanDown ^ 2) 2 q11EdgeS000G028082P05AtanP2 q11EdgeS000G028082P05AtanP3 q11EdgeS000G028082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40db13bc61c9e412 : q11EdgeS000G028082P05AtanP4 = N3.frac (42641954994997942714874639934813149469208833644369878260439092297378569950006081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanP4_exact : (q11EdgeS000G028082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P05AtanP4 = N3.frac (42641954994997942714874639934813149469208833644369878260439092297378569950006081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_40db13bc61c9e412
  have hBridge2 : q11EdgeS000G028082P05AtanP3 = N3.frac (527688744185359665279759142798870652224687415435873444958961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_51ae9cfab8ff3b24
  have hBridge3 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge10 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (527688744185359665279759142798870652224687415435873444958961 : Int) * (80808915226774723921 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (42641954994997942714874639934813149469208833644369878260439092297378569950006081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P05AtanP3 * (q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (42641954994997942714874639934813149469208833644369878260439092297378569950006081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42641954994997942714874639934813149469208833644369878260439092297378569950006081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (42641954994997942714874639934813149469208833644369878260439092297378569950006081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P05AtanP3 * (q11EdgeS000G028082P05AtanDown ^ 2)) = q11EdgeS000G028082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05AtanDown ^ 2) 3 q11EdgeS000G028082P05AtanP3 q11EdgeS000G028082P05AtanP4 q11EdgeS000G028082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f8c277606edeb2c4 : q11EdgeS000G028082P05AtanP5 = N3.frac (3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanP5_exact : (q11EdgeS000G028082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P05AtanP5 = N3.frac (3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f8c277606edeb2c4
  have hBridge2 : q11EdgeS000G028082P05AtanP4 = N3.frac (42641954994997942714874639934813149469208833644369878260439092297378569950006081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_40db13bc61c9e412
  have hBridge3 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge10 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42641954994997942714874639934813149469208833644369878260439092297378569950006081 : Int) * (80808915226774723921 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P05AtanP4 * (q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P05AtanP4 * (q11EdgeS000G028082P05AtanDown ^ 2)) = q11EdgeS000G028082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05AtanDown ^ 2) 4 q11EdgeS000G028082P05AtanP4 q11EdgeS000G028082P05AtanP5 q11EdgeS000G028082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea0b955c247dfb5e : q11EdgeS000G028082P05AtanP6 = N3.frac (278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanP6_exact : (q11EdgeS000G028082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P05AtanP6 = N3.frac (278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ea0b955c247dfb5e
  have hBridge2 : q11EdgeS000G028082P05AtanP5 = N3.frac (3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f8c277606edeb2c4
  have hBridge3 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8989377911 : Int) * (8989377911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (80808915226774723921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P05AtanDown ^ 2) = (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanDown) := pow_two q11EdgeS000G028082P05AtanDown
  have hBridge10 : (q11EdgeS000G028082P05AtanDown ^ 2) = N3.frac (80808915226774723921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3445850126294731749463539409276591027681125162817366660904565910655474473885458481446530791046163601 : Int) * (80808915226774723921 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P05AtanP5 * (q11EdgeS000G028082P05AtanDown ^ 2)) = N3.frac (278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P05AtanP5 * (q11EdgeS000G028082P05AtanDown ^ 2)) = q11EdgeS000G028082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P05AtanDown ^ 2) 5 q11EdgeS000G028082P05AtanP5 q11EdgeS000G028082P05AtanP6 q11EdgeS000G028082P05AtanP5_exact hBridge19
def q11EdgeS000G028082P05AtanSeries : QI := ⟨((75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Rat) / (45045 * 2 ^ 494)), ((75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G028082P05AtanShifted : QI := ⟨((75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Rat) / (45045 * 2 ^ 494)), ((75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G028082P05AtanPositive : QI := ⟨((67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813 : Rat) / (859165191650390625 * 2 ^ 494)), ((67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G028082P05AtanValue : QI := ⟨((422791031283 : Rat) / 274877906944), ((845582062567 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_69db271d16ccccfb : q11EdgeS000G028082P05AtanSeries.lo = N3.frac (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bedfa8f62bb38fb6 : q11EdgeS000G028082P05AtanSeries.hi = N3.frac (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanSeries_exact : atser q11EdgeS000G028082P05AtanRatio = q11EdgeS000G028082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P05AtanRatio q11EdgeS000G028082P05AtanDown q11EdgeS000G028082P05AtanUp q11EdgeS000G028082P05AtanH0 q11EdgeS000G028082P05AtanP6 q11EdgeS000G028082P05AtanSeries
    q11EdgeS000G028082P05AtanDown_exact q11EdgeS000G028082P05AtanUp_exact q11EdgeS000G028082P05AtanH0_exact q11EdgeS000G028082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P05AtanDown = N3.frac (8989377911) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G028082P05AtanUp = N3.frac (35957511645) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P05AtanH0 = N3.frac (8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f27fd7868a139f94
  have hBridge7 : q11EdgeS000G028082P05AtanP6 = N3.frac (278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ea0b955c247dfb5e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8989377911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8989377911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8989377911 : Int) * (8529956912330205830432440879839332723940754827773763590215653275102972414761759026729132745748199457190744119199377813 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (76679006249482915830172795623041102817572482321456079723220649277645466475701686922383724484815643368492665298784037917125688643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanH0) = N3.frac (76679006249482915830172795623041102817572482321456079723220649277645466475701686922383724484815643368492665298784037917125688643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8989377911 : Int) * (278455410739921953953831226884729745239849047016882570645425388856918389562122910125879355045077116372022404382974199521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2503140918503886578736529544779618915063756420227964624640884003788967710659440650552618103693142639206234660357417853656984180631 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanP6) = N3.frac (2503140918503886578736529544779618915063756420227964624640884003788967710659440650552618103693142639206234660357417853656984180631) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2503140918503886578736529544779618915063756420227964624640884003788967710659440650552618103693142639206234660357417853656984180631 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2503140918503886578736529544779618915063756420227964624640884003788967710659440650552618103693142639206234660357417853656984180631 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanP6) / (13 : Rat)) = N3.frac (2503140918503886578736529544779618915063756420227964624640884003788967710659440650552618103693142639206234660357417853656984180631) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((76679006249482915830172795623041102817572482321456079723220649277645466475701686922383724484815643368492665298784037917125688643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2503140918503886578736529544779618915063756420227964624640884003788967710659440650552618103693142639206234660357417853656984180631 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanH0) - ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanP6) / (13 : Rat))) = N3.frac (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((76679006249482915830172795623041102817572482321456079723220649277645466475701686922383724484815643368492665298784037917125688643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2503140918503886578736529544779618915063756420227964624640884003788967710659440650552618103693142639206234660357417853656984180631 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75318124762880517932037033744800388888552950676506081978489444254098189566794107157407618498867642380457428561365926567202790685969323297040292398828239 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanH0) + ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanP6) / (13 : Rat))) = N3.frac (75318124762880517932037033744800388888552950676506081978489444254098189566794107157407618498867642380457428561365926567202790685969323297040292398828239) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35957511645 : Int) * 274877906944 - (8989377911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G028082P05AtanUp - q11EdgeS000G028082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((75318124762880517932037033744800388888552950676506081978489444254098189566794107157407618498867642380457428561365926567202790685969323297040292398828239 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanH0) + ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P05AtanUp - q11EdgeS000G028082P05AtanDown)) = N3.frac (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P05AtanSeries.lo = N3.frac (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69db271d16ccccfb
  have hBridge52 : q11EdgeS000G028082P05AtanSeries.hi = N3.frac (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bedfa8f62bb38fb6
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanH0) - ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanP6) / (13 : Rat))) = q11EdgeS000G028082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanH0) + ((q11EdgeS000G028082P05AtanDown * q11EdgeS000G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P05AtanUp - q11EdgeS000G028082P05AtanDown)) = q11EdgeS000G028082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ec1f9c7445a7c94d : q11EdgeS000G028082P05AtanShifted.lo = N3.frac (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39efeb46376e99c0 : q11EdgeS000G028082P05AtanShifted.hi = N3.frac (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanShifted_exact : atanS q11EdgeS000G028082P05AtanReduced = q11EdgeS000G028082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P05AtanReduced q11EdgeS000G028082P05AtanRatio q11EdgeS000G028082P05AtanIndex q11EdgeS000G028082P05AtanSeries q11EdgeS000G028082P05AtanShifted
    q11EdgeS000G028082P05AtanIndex_exact q11EdgeS000G028082P05AtanRatio_exact q11EdgeS000G028082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P05AtanSeries.lo = N3.frac (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69db271d16ccccfb
  have hBridge5 : q11EdgeS000G028082P05AtanSeries.hi = N3.frac (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bedfa8f62bb38fb6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P05AtanSeries.lo) = N3.frac (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P05AtanSeries.hi) = N3.frac (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P05AtanShifted.lo = N3.frac (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec1f9c7445a7c94d
  have hBridge17 : q11EdgeS000G028082P05AtanShifted.hi = N3.frac (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39efeb46376e99c0
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P05AtanSeries.lo) = q11EdgeS000G028082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P05AtanSeries.hi) = q11EdgeS000G028082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bdb79ed4dac00b6b : q11EdgeS000G028082P05AtanPositive.lo = N3.frac (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc1ca3290f33f18e : q11EdgeS000G028082P05AtanPositive.hi = N3.frac (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P05AtanPositive_exact : atanP q11EdgeS000G028082P05AtanMagnitude = q11EdgeS000G028082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P05AtanMagnitude q11EdgeS000G028082P05AtanReduced q11EdgeS000G028082P05AtanShifted q11EdgeS000G028082P05AtanPositive
    q11EdgeS000G028082P05AtanReduced_exact q11EdgeS000G028082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P05AtanMagnitude = N3.frac (3827274942271129720597) (125164009025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125164009025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125164009024999999999 rfl
  have hInt7 : (1 : Int) * 125164009025000000000 < (3827274942271129720597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3702110933246129720596 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P05AtanShifted.lo = N3.frac (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec1f9c7445a7c94d
  have hBridge24 : q11EdgeS000G028082P05AtanShifted.hi = N3.frac (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39efeb46376e99c0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (75318124764975906753534352937427223507837121188503507584387699743722492032207988548323971104066252036739123269249737625491063325010351529383393018317519 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P05AtanShifted.hi) = N3.frac (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (75318124762880517914690267179568454897908800931183322897097612261918394718032781011150072263997718672127785102772448077503584489692417571197392027055409 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P05AtanShifted.lo) = N3.frac (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P05AtanPositive.lo = N3.frac (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bdb79ed4dac00b6b
  have hBridge46 : q11EdgeS000G028082P05AtanPositive.hi = N3.frac (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc1ca3290f33f18e
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P05AtanShifted.hi) = q11EdgeS000G028082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P05AtanShifted.lo) = q11EdgeS000G028082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P05AtanValue_exact : atanI q11EdgeS000G028082P05AtanArgument = q11EdgeS000G028082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P05AtanArgument q11EdgeS000G028082P05AtanMagnitude q11EdgeS000G028082P05AtanPositive q11EdgeS000G028082P05AtanValue
    q11EdgeS000G028082P05AtanMagnitude_exact q11EdgeS000G028082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P05AtanArgument = N3.frac (3827274942271129720597) (125164009025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125164009025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125164009024999999999 rfl
  have hInt7 : (0 : Int) * 125164009025000000000 ≤ (3827274942271129720597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827274942271129720597 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P05AtanPositive.lo = N3.frac (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bdb79ed4dac00b6b
  have hBridge10 : q11EdgeS000G028082P05AtanPositive.hi = N3.frac (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc1ca3290f33f18e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691164125132 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12381834395069003561734302470199760192678196047060800875140796680668956509025363676714769127351240293690183606209894654213677659269502090736692571291384978296052645888 rfl
  have hInt13 : (67589691221608671923727836516695810039279685134665680257522168899514654890234978574214376606446097309743006339891716163179535896121459739264995028559514351318731664813 : Int) * 1099511627776 < ((1691164125132 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31561654182738455832823212284810607383086054995546582090625054958807565358204743310259977251553445906589317678903780760888026735878479412895132734308615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P05AtanPositive.lo) = N3.frac (1691164125132) 1099511627776 := root129_rdn_cert (1691164125132 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691164125134 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12381835000438948801532825333798141877382280102574446691212951827187213104767163986079241003076695782823755582625585404362837291181341555883685670186226466087675887615 rfl
  have hInt17 : (67589691221648638294317352348215881588608588436004975119984617616767717464895335686132880028008896811745814836008905181567779541221152528079585905867859811510230635091 : Int) * 1099511627776 ≤ (1691164125134 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31561653577368510593024689421212225698381970940032936274552899812289308762462943000895505375827990417455745702488090010738867103966639947748139635413773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G028082P05AtanPositive.hi) = N3.frac (1691164125134) 1099511627776 := root129_rup_cert (1691164125134 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P05AtanValue.lo = N3.frac (422791031283) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G028082P05AtanValue.hi = N3.frac (845582062567) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691164125132 : Int) * 274877906944 = (422791031283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P05AtanPositive.lo) = q11EdgeS000G028082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691164125134 : Int) * 549755813888 = (845582062567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P05AtanPositive.hi) = q11EdgeS000G028082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P05 : EV := ⟨⟨((-881233531855 : Rat) / 1099511627776), ((-220308382963 : Rat) / 274877906944)⟩, ⟨((936605596201 : Rat) / 2199023255552), ((936605596203 : Rat) / 2199023255552)⟩, ⟨((422791031283 : Rat) / 274877906944), ((845582062567 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G028082P05AtU_exact : edge q11EdgeS000G028082P05U q11EdgeS000G028082Y = q11EdgeS000G028082P05 := by
  refine q11Edge082_exact q11EdgeS000G028082P05U q11EdgeS000G028082Y q11EdgeS000G028082P05LogArgument q11EdgeS000G028082P05AtanArgument q11EdgeS000G028082P05LogValue q11EdgeS000G028082P05AtanValue q11EdgeS000G028082P05
    q11EdgeS000G028082P05LogArgument_exact q11EdgeS000G028082P05AtanArgument_exact q11EdgeS000G028082P05LogValue_exact q11EdgeS000G028082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P05U = N3.frac (3827274942271129720597) (2501194945112046702500) := rfl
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
  have hInt18 : (0 : Int) * 2501194945112046702500 ≤ (3827274942271129720597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827274942271129720597 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P05LogValue.lo = N3.frac (936605596201) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082P05LogValue.hi = N3.frac (936605596203) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936605596201 : Int) * (2199023255552 : Int) = (936605596201 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.lo) = N3.frac (936605596201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936605596203 : Int) * (2199023255552 : Int) = (936605596203 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.hi) = N3.frac (936605596203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P05AtanValue.lo = N3.frac (422791031283) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G028082P05AtanValue.hi = N3.frac (845582062567) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936605596201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262417659351 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262417659351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827274942271129720597 : Int) * (-1262417659351 : Int) * (5500185850970498889145416417280000 : Int) = (-4831619474314653229898555354352547 : Int) * 2501194945112046702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4831619474314653229898555354352547) (5500185850970498889145416417280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (422791031283 : Int) * (2148510098035351128572428288 : Int) = (165369438922482716653359375 : Int) * 1000477978044818681 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P05AtanValue.lo) = N3.frac (165369438922482716653359375) (2148510098035351128572428288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4831619474314653229898555354352547 : Int) * 2148510098035351128572428288 + (165369438922482716653359375 : Int) * 5500185850970498889145416417280000) * (5500185850970498889145416417280000 : Int) = (-4408273710673097475265955354352547 : Int) * 5500185850970498889145416417280000 * 2148510098035351128572428288 := rfl
  have hBridge57 : ((q11EdgeS000G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P05AtanValue.lo)) = N3.frac (-4408273710673097475265955354352547) (5500185850970498889145416417280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936605596203 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262417659349 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262417659349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2501194945112046702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3827274942271129720597 : Int) * (-1262417659349 : Int) * (5500185850970498889145416417280000 : Int) = (-4831619474306998680014013094911353 : Int) * 2501194945112046702500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4831619474306998680014013094911353) (5500185850970498889145416417280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (845582062567 : Int) * (4297020196070702257144856576 : Int) = (330738877845356570834921875 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P05AtanValue.hi) = N3.frac (330738877845356570834921875) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4831619474306998680014013094911353 : Int) * 4297020196070702257144856576 + (330738877845356570834921875 : Int) * 5500185850970498889145416417280000) * (5500185850970498889145416417280000 : Int) = (-4408273710664942269345313094911353 : Int) * 5500185850970498889145416417280000 * 4297020196070702257144856576 := rfl
  have hBridge77 : ((q11EdgeS000G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P05AtanValue.hi)) = N3.frac (-4408273710664942269345313094911353) (5500185850970498889145416417280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500185850970498889145416417280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-881233531855 : Int) * 5500185850970498889145416417280000 ≤ (-4408273710673097475265955354352547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5306345851382961904443013912854528 rfl
  have hInt80 : (-4408273710673097475265955354352547 : Int) * 1099511627776 < ((-881233531855 : Int)+1) * 5500185850970498889145416417280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193839999587536984702402504425471 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P05AtanValue.lo))) = N3.frac (-881233531855) 1099511627776 := root129_rdn_cert (-881233531855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5500185850970498889145416417280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-881233531852 : Int)-1) * 5500185850970498889145416417280000 < (-4408273710664942269345313094911353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3272717886095807483713900167299071 rfl
  have hInt84 : (-4408273710664942269345313094911353 : Int) * 1099511627776 ≤ (-881233531852 : Int) * 5500185850970498889145416417280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2227467964874691405431516249980928 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P05AtanValue.hi))) = N3.frac (-881233531852) 1099511627776 := root129_rup_cert (-881233531852 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P05.g.lo = N3.frac (-881233531855) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-881233531855 : Int) * 1099511627776 = (-881233531855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P05AtanValue.lo))) = q11EdgeS000G028082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P05.g.hi = N3.frac (-220308382963) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-881233531852 : Int) * 274877906944 = (-220308382963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P05AtanValue.hi))) = q11EdgeS000G028082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P05.l.lo = N3.frac (936605596201) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936605596201 : Int) * 2199023255552 = (936605596201 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.lo) = q11EdgeS000G028082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P05.l.hi = N3.frac (936605596203) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936605596203 : Int) * 2199023255552 = (936605596203 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P05LogValue.hi) = q11EdgeS000G028082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P05.a.lo = N3.frac (422791031283) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (422791031283 : Int) * 274877906944 = (422791031283 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G028082P05AtanValue.lo = q11EdgeS000G028082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P05.a.hi = N3.frac (845582062567) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (845582062567 : Int) * 549755813888 = (845582062567 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G028082P05AtanValue.hi = q11EdgeS000G028082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P05_exact : edge (q11EdgeS000G028082X - pinnedEdge 5) q11EdgeS000G028082Y = q11EdgeS000G028082P05 := by
  rw [q11EdgeS000G028082P05U_exact]
  exact q11EdgeS000G028082P05AtU_exact

end Li2Lean.P0.Q11Data
end
