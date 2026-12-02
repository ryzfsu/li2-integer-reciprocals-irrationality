/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082P02U : Rat := ((9506352968291126040301 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082P02LogArgument : Rat := ((91405010053527305433662252298077339476170601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082P02AtanArgument : Rat := ((9506352968291126040301 : Rat) / 1016987362650000000000)
theorem q11EdgeS002G035082P02U_exact : q11EdgeS002G035082X - pinnedEdge 2 = q11EdgeS002G035082P02U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (16 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (9506352968291126040301 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 2) = N3.frac (9506352968291126040301) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P02U = N3.frac (9506352968291126040301) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9506352968291126040301 : Int) * 5039444834987502245000 = (9506352968291126040301 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 2) = q11EdgeS002G035082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P02LogArgument_exact : q11EdgeS002G035082P02U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P02LogArgument := by
  have hBridge1 : q11EdgeS002G035082P02U = N3.frac (9506352968291126040301) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9506352968291126040301 : Int) * (9506352968291126040301 : Int) * (25396004244882213731232465343880040025000000 : Int) = (90370746757737502818639752298077339476170601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082P02U * q11EdgeS002G035082P02U) = N3.frac (90370746757737502818639752298077339476170601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02U ^ 2) = (q11EdgeS002G035082P02U * q11EdgeS002G035082P02U) := pow_two q11EdgeS002G035082P02U
  have hBridge8 : (q11EdgeS002G035082P02U ^ 2) = N3.frac (90370746757737502818639752298077339476170601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90370746757737502818639752298077339476170601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (91405010053527305433662252298077339476170601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P02U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (91405010053527305433662252298077339476170601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P02LogArgument = N3.frac (91405010053527305433662252298077339476170601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91405010053527305433662252298077339476170601 : Int) * 25396004244882213731232465343880040025000000 = (91405010053527305433662252298077339476170601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082P02U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P02AtanArgument_exact : q11EdgeS002G035082P02U / q11EdgeS002G035082Y = q11EdgeS002G035082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P02U = N3.frac (9506352968291126040301) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9506352968291126040301 : Int) * 1007888966997500449 * (1016987362650000000000 : Int) = (9506352968291126040301 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P02U / q11EdgeS002G035082Y) = N3.frac (9506352968291126040301) (1016987362650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P02AtanArgument = N3.frac (9506352968291126040301) (1016987362650000000000) := rfl
  have hInt10 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9506352968291126040301 : Int) * 1016987362650000000000 = (9506352968291126040301 : Int) * 1016987362650000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P02U / q11EdgeS002G035082Y) = q11EdgeS002G035082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P02LogK : Int := 2
def q11EdgeS002G035082P02LogDown : Rat := ((247334360215 : Rat) / 274877906944)
def q11EdgeS002G035082P02LogUp : Rat := ((989337440861 : Rat) / 1099511627776)
def q11EdgeS002G035082P02LogY : Rat := ((-27543546729 : Rat) / 522212267159)
theorem q11EdgeS002G035082P02LogK_exact : logRed q11EdgeS002G035082P02LogArgument = q11EdgeS002G035082P02LogK := by
  have hBridge1 : q11EdgeS002G035082P02LogArgument = N3.frac (91405010053527305433662252298077339476170601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11313539772921120643794518660726569587189401 : Int) * 91405010053527305433662252298077339476170601 + (-40719563861831929147695165231436164607979119 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P02LogArgument.num = (91405010053527305433662252298077339476170601 : Int) ∧ q11EdgeS002G035082P02LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (11313539772921120643794518660726569587189401) (-40719563861831929147695165231436164607979119) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91405010053527305433662252298077339476170601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91405010053527305433662252298077339476170601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91405010053527305433662252298077339476170601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91405010053527305433662252298077339476170601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (91405010053527305433662252298077339476170601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P02LogArgument / pow2z (2 : Int)) = N3.frac (91405010053527305433662252298077339476170601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101584016979528854924929861375520160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101584016979528854924929861375520160099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91405010053527305433662252298077339476170601 : Int) * 3 ≤ (4 : Int) * 101584016979528854924929861375520160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132121037757533503398732688607848621971488197 rfl
  have hBridge42 : (q11EdgeS002G035082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101584016979528854924929861375520160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101584016979528854924929861375520160099999999 rfl
  have hInt45 : (2 : Int) * 101584016979528854924929861375520160100000000 ≤ (91405010053527305433662252298077339476170601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71046996201524206451127034143191698228511803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91405010053527305433662252298077339476170601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G035082P02LogDown_exact : rdn (q11EdgeS002G035082P02LogArgument / pow2z q11EdgeS002G035082P02LogK) = q11EdgeS002G035082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogArgument = N3.frac (91405010053527305433662252298077339476170601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91405010053527305433662252298077339476170601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (91405010053527305433662252298077339476170601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P02LogArgument / pow2z q11EdgeS002G035082P02LogK) = N3.frac (91405010053527305433662252298077339476170601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101584016979528854924929861375520160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (989337440860 : Int) * 101584016979528854924929861375520160100000000 ≤ (91405010053527305433662252298077339476170601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29588147872796141013737637912198982586213376 rfl
  have hInt18 : (91405010053527305433662252298077339476170601 : Int) * 1099511627776 < ((989337440860 : Int)+1) * 101584016979528854924929861375520160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71995869106732713911192223463321177513786623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P02LogArgument / pow2z q11EdgeS002G035082P02LogK)) = N3.frac (989337440860) 1099511627776 := root129_rdn_cert (989337440860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P02LogDown = N3.frac (247334360215) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989337440860 : Int) * 274877906944 = (247334360215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P02LogArgument / pow2z q11EdgeS002G035082P02LogK)) = q11EdgeS002G035082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P02LogUp_exact : rup (q11EdgeS002G035082P02LogArgument / pow2z q11EdgeS002G035082P02LogK) = q11EdgeS002G035082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogArgument = N3.frac (91405010053527305433662252298077339476170601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91405010053527305433662252298077339476170601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (91405010053527305433662252298077339476170601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P02LogArgument / pow2z q11EdgeS002G035082P02LogK) = N3.frac (91405010053527305433662252298077339476170601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101584016979528854924929861375520160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((989337440861 : Int)-1) * 101584016979528854924929861375520160100000000 < (91405010053527305433662252298077339476170601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29588147872796141013737637912198982586213375 rfl
  have hInt18 : (91405010053527305433662252298077339476170601 : Int) * 1099511627776 ≤ (989337440861 : Int) * 101584016979528854924929861375520160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71995869106732713911192223463321177513786624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P02LogArgument / pow2z q11EdgeS002G035082P02LogK)) = N3.frac (989337440861) 1099511627776 := root129_rup_cert (989337440861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P02LogUp = N3.frac (989337440861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989337440861 : Int) * 1099511627776 = (989337440861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P02LogArgument / pow2z q11EdgeS002G035082P02LogK)) = q11EdgeS002G035082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P02LogY_exact : logCoordinate q11EdgeS002G035082P02LogDown = q11EdgeS002G035082P02LogY := by
  have hBridge1 : q11EdgeS002G035082P02LogDown = N3.frac (247334360215) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((247334360215 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-27543546729 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P02LogDown - (1 : Rat)) = N3.frac (-27543546729) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((247334360215 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (522212267159 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P02LogDown + (1 : Rat)) = N3.frac (522212267159) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27543546729 : Int) * 274877906944 * (522212267159 : Int) = (-27543546729 : Int) * 274877906944 * (522212267159 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P02LogDown - (1 : Rat)) / (q11EdgeS002G035082P02LogDown + (1 : Rat))) = N3.frac (-27543546729) (522212267159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P02LogDown = ((q11EdgeS002G035082P02LogDown - (1 : Rat)) / (q11EdgeS002G035082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P02LogDown = N3.frac (-27543546729) (522212267159) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt23 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27543546729 : Int) * 522212267159 = (-27543546729 : Int) * 522212267159 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P02LogDown = q11EdgeS002G035082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P02LogH0 : Rat := ((581212085110739312409147759989599075418667039563645879956556994905346895837487324041276924444467193618553129590813186252 : Rat) / 580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385)
def q11EdgeS002G035082P02LogH1 : Rat := ((2132863329964281930775126434982605548325584472091670536785686137022718546476390279879896636481761 : Rat) / 6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755)
def q11EdgeS002G035082P02LogH2 : Rat := ((1564721809785784327024323359332568418973343099621106260091955914064918112 : Rat) / 7808060083130283863726696117687621207573244464755183324887984431550500785)
def q11EdgeS002G035082P02LogH3 : Rat := ((819826163527088000416723734274757148153386128151 : Rat) / 5726364691517865601994424274279695101718077173997)
def q11EdgeS002G035082P02LogH4 : Rat := ((3006589994382484148639060 : Rat) / 26997859545162936203196819)
def q11EdgeS002G035082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P02LogP1 : Rat := ((758646966412606599441 : Rat) / 272705651971342789931281)
def q11EdgeS002G035082P02LogP2 : Rat := ((575545219647050645805228097914265821512481 : Rat) / 74368372617115137688239276289346689632702300961)
def q11EdgeS002G035082P02LogP3 : Rat := ((436635634918512319191569912631406810307691047159043048749123121 : Rat) / 20280675540598139905783626279708107032657777830532943701007751770261041)
def q11EdgeS002G035082P02LogP4 : Rat := ((331252299858571772706797412155001876836721575449515878253645467143205765686438775361 : Rat) / 5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521)
def q11EdgeS002G035082P02LogP5 : Rat := ((251303552404904589458909208679626551761458744602087702447094369583816959511305712219604350917146707173201 : Rat) / 1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401)
def q11EdgeS002G035082P02LogP6 : Rat := ((190650677680692374497707873020954252301333585466650973943279240576385681077793299362815797656382178220211327543411066416780641 : Rat) / 411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681)
theorem q11EdgeS002G035082P02LogH6_exact : hsum (q11EdgeS002G035082P02LogY ^ 2) 6 0 = q11EdgeS002G035082P02LogH6 := by
  have hBridge1 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt2 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge6 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge8 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P02LogH5_exact : hsum (q11EdgeS002G035082P02LogY ^ 2) 5 1 = q11EdgeS002G035082P02LogH5 := by
  have hBridge1 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt2 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge6 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge8 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758646966412606599441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 272705651971342789931281 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH6)) = q11EdgeS002G035082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 5 0 q11EdgeS002G035082P02LogH6 q11EdgeS002G035082P02LogH5 q11EdgeS002G035082P02LogH6_exact hBridge32
theorem q11EdgeS002G035082P02LogH4_exact : hsum (q11EdgeS002G035082P02LogY ^ 2) 4 2 = q11EdgeS002G035082P02LogH4 := by
  have hBridge1 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt2 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge6 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge8 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogH4 = N3.frac (3006589994382484148639060) (26997859545162936203196819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2999762171684770689244091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758646966412606599441 : Int) * (1 : Int) * (2999762171684770689244091 : Int) = (758646966412606599441 : Int) * 272705651971342789931281 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH5) = N3.frac (758646966412606599441) (2999762171684770689244091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2999762171684770689244091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26997859545162936203196819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2999762171684770689244091 + (758646966412606599441 : Int) * 9) * (26997859545162936203196819 : Int) = (3006589994382484148639060 : Int) * 9 * 2999762171684770689244091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH5)) = N3.frac (3006589994382484148639060) (26997859545162936203196819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26997859545162936203196819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26997859545162936203196819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3006589994382484148639060 : Int) * 26997859545162936203196819 = (3006589994382484148639060 : Int) * 26997859545162936203196819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH5)) = q11EdgeS002G035082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 4 1 q11EdgeS002G035082P02LogH5 q11EdgeS002G035082P02LogH4 q11EdgeS002G035082P02LogH5_exact hBridge32
theorem q11EdgeS002G035082P02LogH3_exact : hsum (q11EdgeS002G035082P02LogY ^ 2) 3 3 = q11EdgeS002G035082P02LogH3 := by
  have hBridge1 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt2 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge6 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge8 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogH3 = N3.frac (819826163527088000416723734274757148153386128151) (5726364691517865601994424274279695101718077173997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P02LogH4 = N3.frac (3006589994382484148639060) (26997859545162936203196819) := rfl
  have hInt19 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26997859545162936203196819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (818052098788266514570632039182813585959725310571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758646966412606599441 : Int) * (3006589994382484148639060 : Int) * (818052098788266514570632039182813585959725310571 : Int) = (253437819831640835155956441706223170522973940 : Int) * 272705651971342789931281 * 26997859545162936203196819 := rfl
  have hBridge23 : ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH4) = N3.frac (253437819831640835155956441706223170522973940) (818052098788266514570632039182813585959725310571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (818052098788266514570632039182813585959725310571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5726364691517865601994424274279695101718077173997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 818052098788266514570632039182813585959725310571 + (253437819831640835155956441706223170522973940 : Int) * 7) * (5726364691517865601994424274279695101718077173997 : Int) = (819826163527088000416723734274757148153386128151 : Int) * 7 * 818052098788266514570632039182813585959725310571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH4)) = N3.frac (819826163527088000416723734274757148153386128151) (5726364691517865601994424274279695101718077173997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5726364691517865601994424274279695101718077173997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5726364691517865601994424274279695101718077173997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (819826163527088000416723734274757148153386128151 : Int) * 5726364691517865601994424274279695101718077173997 = (819826163527088000416723734274757148153386128151 : Int) * 5726364691517865601994424274279695101718077173997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH4)) = q11EdgeS002G035082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 3 2 q11EdgeS002G035082P02LogH4 q11EdgeS002G035082P02LogH3 q11EdgeS002G035082P02LogH4_exact hBridge32
theorem q11EdgeS002G035082P02LogH2_exact : hsum (q11EdgeS002G035082P02LogY ^ 2) 2 4 = q11EdgeS002G035082P02LogH2 := by
  have hBridge1 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt2 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge6 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge8 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogH2 = N3.frac (1564721809785784327024323359332568418973343099621106260091955914064918112) (7808060083130283863726696117687621207573244464755183324887984431550500785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P02LogH3 = N3.frac (819826163527088000416723734274757148153386128151) (5726364691517865601994424274279695101718077173997) := rfl
  have hInt19 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5726364691517865601994424274279695101718077173997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1561612016626056772745339223537524241514648892951036664977596886310100157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758646966412606599441 : Int) * (819826163527088000416723734274757148153386128151 : Int) * (1561612016626056772745339223537524241514648892951036664977596886310100157 : Int) = (621958631945510855796827159008835491738841334013919022871805550963591 : Int) * 272705651971342789931281 * 5726364691517865601994424274279695101718077173997 := rfl
  have hBridge23 : ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH3) = N3.frac (621958631945510855796827159008835491738841334013919022871805550963591) (1561612016626056772745339223537524241514648892951036664977596886310100157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1561612016626056772745339223537524241514648892951036664977596886310100157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7808060083130283863726696117687621207573244464755183324887984431550500785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1561612016626056772745339223537524241514648892951036664977596886310100157 + (621958631945510855796827159008835491738841334013919022871805550963591 : Int) * 5) * (7808060083130283863726696117687621207573244464755183324887984431550500785 : Int) = (1564721809785784327024323359332568418973343099621106260091955914064918112 : Int) * 5 * 1561612016626056772745339223537524241514648892951036664977596886310100157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH3)) = N3.frac (1564721809785784327024323359332568418973343099621106260091955914064918112) (7808060083130283863726696117687621207573244464755183324887984431550500785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7808060083130283863726696117687621207573244464755183324887984431550500785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7808060083130283863726696117687621207573244464755183324887984431550500785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1564721809785784327024323359332568418973343099621106260091955914064918112 : Int) * 7808060083130283863726696117687621207573244464755183324887984431550500785 = (1564721809785784327024323359332568418973343099621106260091955914064918112 : Int) * 7808060083130283863726696117687621207573244464755183324887984431550500785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH3)) = q11EdgeS002G035082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 2 3 q11EdgeS002G035082P02LogH3 q11EdgeS002G035082P02LogH2 q11EdgeS002G035082P02LogH3_exact hBridge32
theorem q11EdgeS002G035082P02LogH1_exact : hsum (q11EdgeS002G035082P02LogY ^ 2) 1 5 = q11EdgeS002G035082P02LogH1 := by
  have hBridge1 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt2 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge6 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge8 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogH1 = N3.frac (2132863329964281930775126434982605548325584472091670536785686137022718546476390279879896636481761) (6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P02LogH2 = N3.frac (1564721809785784327024323359332568418973343099621106260091955914064918112) (7808060083130283863726696117687621207573244464755183324887984431550500785) := rfl
  have hInt19 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7808060083130283863726696117687621207573244464755183324887984431550500785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2129302115601461043971223731684814183658095263659197590222052947868504048265286091247371286555585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758646966412606599441 : Int) * (1564721809785784327024323359332568418973343099621106260091955914064918112 : Int) * (2129302115601461043971223731684814183658095263659197590222052947868504048265286091247371286555585 : Int) = (1187071454273628934634234432597121555829736144157648854544396384738166070368062877508449975392 : Int) * 272705651971342789931281 * 7808060083130283863726696117687621207573244464755183324887984431550500785 := rfl
  have hBridge23 : ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH2) = N3.frac (1187071454273628934634234432597121555829736144157648854544396384738166070368062877508449975392) (2129302115601461043971223731684814183658095263659197590222052947868504048265286091247371286555585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2129302115601461043971223731684814183658095263659197590222052947868504048265286091247371286555585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2129302115601461043971223731684814183658095263659197590222052947868504048265286091247371286555585 + (1187071454273628934634234432597121555829736144157648854544396384738166070368062877508449975392 : Int) * 3) * (6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755 : Int) = (2132863329964281930775126434982605548325584472091670536785686137022718546476390279879896636481761 : Int) * 3 * 2129302115601461043971223731684814183658095263659197590222052947868504048265286091247371286555585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH2)) = N3.frac (2132863329964281930775126434982605548325584472091670536785686137022718546476390279879896636481761) (6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2132863329964281930775126434982605548325584472091670536785686137022718546476390279879896636481761 : Int) * 6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755 = (2132863329964281930775126434982605548325584472091670536785686137022718546476390279879896636481761 : Int) * 6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH2)) = q11EdgeS002G035082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 1 4 q11EdgeS002G035082P02LogH2 q11EdgeS002G035082P02LogH1 q11EdgeS002G035082P02LogH2_exact hBridge32
theorem q11EdgeS002G035082P02LogH0_exact : hsum (q11EdgeS002G035082P02LogY ^ 2) 0 6 = q11EdgeS002G035082P02LogH0 := by
  have hBridge1 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt2 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge6 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge8 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P02LogH0 = N3.frac (581212085110739312409147759989599075418667039563645879956556994905346895837487324041276924444467193618553129590813186252) (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P02LogH1 = N3.frac (2132863329964281930775126434982605548325584472091670536785686137022718546476390279879896636481761) (6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755) := rfl
  have hInt19 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (758646966412606599441 : Int) * (2132863329964281930775126434982605548325584472091670536785686137022718546476390279879896636481761 : Int) * (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 : Int) = (539363431683364286933380528538158881872323099069845375710863176228206251319040982695213377944827763354813049476431867 : Int) * 272705651971342789931281 * 6387906346804383131913671195054442550974285790977592770666158843605512144795858273742113859666755 := rfl
  have hBridge23 : ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH1) = N3.frac (539363431683364286933380528538158881872323099069845375710863176228206251319040982695213377944827763354813049476431867) (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 + (539363431683364286933380528538158881872323099069845375710863176228206251319040982695213377944827763354813049476431867 : Int) * 1) * (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 : Int) = (581212085110739312409147759989599075418667039563645879956556994905346895837487324041276924444467193618553129590813186252 : Int) * 1 * 580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH1)) = N3.frac (581212085110739312409147759989599075418667039563645879956556994905346895837487324041276924444467193618553129590813186252) (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (581212085110739312409147759989599075418667039563645879956556994905346895837487324041276924444467193618553129590813186252 : Int) * 580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 = (581212085110739312409147759989599075418667039563645879956556994905346895837487324041276924444467193618553129590813186252 : Int) * 580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P02LogY ^ 2) * q11EdgeS002G035082P02LogH1)) = q11EdgeS002G035082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 0 5 q11EdgeS002G035082P02LogH1 q11EdgeS002G035082P02LogH0 q11EdgeS002G035082P02LogH1_exact hBridge32
theorem q11EdgeS002G035082P02LogP0_exact : (q11EdgeS002G035082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P02LogP0 := by
  have hBridge1 : q11EdgeS002G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P02LogP1_exact : (q11EdgeS002G035082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P02LogP1 := by
  have hBridge1 : q11EdgeS002G035082P02LogP1 = N3.frac (758646966412606599441) (272705651971342789931281) := rfl
  have hBridge2 : q11EdgeS002G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt4 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge8 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge10 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (758646966412606599441 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 1 * 272705651971342789931281 := rfl
  have hBridge15 : (q11EdgeS002G035082P02LogP0 * (q11EdgeS002G035082P02LogY ^ 2)) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (758646966412606599441 : Int) * 272705651971342789931281 = (758646966412606599441 : Int) * 272705651971342789931281 := rfl
  have hBridge19 : (q11EdgeS002G035082P02LogP0 * (q11EdgeS002G035082P02LogY ^ 2)) = q11EdgeS002G035082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 0 q11EdgeS002G035082P02LogP0 q11EdgeS002G035082P02LogP1 q11EdgeS002G035082P02LogP0_exact hBridge19
theorem q11EdgeS002G035082P02LogP2_exact : (q11EdgeS002G035082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P02LogP2 := by
  have hBridge1 : q11EdgeS002G035082P02LogP2 = N3.frac (575545219647050645805228097914265821512481) (74368372617115137688239276289346689632702300961) := rfl
  have hBridge2 : q11EdgeS002G035082P02LogP1 = N3.frac (758646966412606599441) (272705651971342789931281) := rfl
  have hBridge3 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt4 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge8 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge10 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge9.trans hBridge8
  have hInt11 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74368372617115137688239276289346689632702300961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (758646966412606599441 : Int) * (758646966412606599441 : Int) * (74368372617115137688239276289346689632702300961 : Int) = (575545219647050645805228097914265821512481 : Int) * 272705651971342789931281 * 272705651971342789931281 := rfl
  have hBridge15 : (q11EdgeS002G035082P02LogP1 * (q11EdgeS002G035082P02LogY ^ 2)) = N3.frac (575545219647050645805228097914265821512481) (74368372617115137688239276289346689632702300961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74368372617115137688239276289346689632702300961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74368372617115137688239276289346689632702300961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575545219647050645805228097914265821512481 : Int) * 74368372617115137688239276289346689632702300961 = (575545219647050645805228097914265821512481 : Int) * 74368372617115137688239276289346689632702300961 := rfl
  have hBridge19 : (q11EdgeS002G035082P02LogP1 * (q11EdgeS002G035082P02LogY ^ 2)) = q11EdgeS002G035082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 1 q11EdgeS002G035082P02LogP1 q11EdgeS002G035082P02LogP2 q11EdgeS002G035082P02LogP1_exact hBridge19
theorem q11EdgeS002G035082P02LogP3_exact : (q11EdgeS002G035082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P02LogP3 := by
  have hBridge1 : q11EdgeS002G035082P02LogP3 = N3.frac (436635634918512319191569912631406810307691047159043048749123121) (20280675540598139905783626279708107032657777830532943701007751770261041) := rfl
  have hBridge2 : q11EdgeS002G035082P02LogP2 = N3.frac (575545219647050645805228097914265821512481) (74368372617115137688239276289346689632702300961) := rfl
  have hBridge3 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt4 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge8 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge10 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge9.trans hBridge8
  have hInt11 : (74368372617115137688239276289346689632702300961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20280675540598139905783626279708107032657777830532943701007751770261041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (575545219647050645805228097914265821512481 : Int) * (758646966412606599441 : Int) * (20280675540598139905783626279708107032657777830532943701007751770261041 : Int) = (436635634918512319191569912631406810307691047159043048749123121 : Int) * 74368372617115137688239276289346689632702300961 * 272705651971342789931281 := rfl
  have hBridge15 : (q11EdgeS002G035082P02LogP2 * (q11EdgeS002G035082P02LogY ^ 2)) = N3.frac (436635634918512319191569912631406810307691047159043048749123121) (20280675540598139905783626279708107032657777830532943701007751770261041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20280675540598139905783626279708107032657777830532943701007751770261041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20280675540598139905783626279708107032657777830532943701007751770261041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436635634918512319191569912631406810307691047159043048749123121 : Int) * 20280675540598139905783626279708107032657777830532943701007751770261041 = (436635634918512319191569912631406810307691047159043048749123121 : Int) * 20280675540598139905783626279708107032657777830532943701007751770261041 := rfl
  have hBridge19 : (q11EdgeS002G035082P02LogP2 * (q11EdgeS002G035082P02LogY ^ 2)) = q11EdgeS002G035082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 2 q11EdgeS002G035082P02LogP2 q11EdgeS002G035082P02LogP3 q11EdgeS002G035082P02LogP2_exact hBridge19
theorem q11EdgeS002G035082P02LogP4_exact : (q11EdgeS002G035082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P02LogP4 := by
  have hBridge1 : q11EdgeS002G035082P02LogP4 = N3.frac (331252299858571772706797412155001876836721575449515878253645467143205765686438775361) (5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521) := rfl
  have hBridge2 : q11EdgeS002G035082P02LogP3 = N3.frac (436635634918512319191569912631406810307691047159043048749123121) (20280675540598139905783626279708107032657777830532943701007751770261041) := rfl
  have hBridge3 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt4 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge8 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge10 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge9.trans hBridge8
  have hInt11 : (20280675540598139905783626279708107032657777830532943701007751770261041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436635634918512319191569912631406810307691047159043048749123121 : Int) * (758646966412606599441 : Int) * (5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521 : Int) = (331252299858571772706797412155001876836721575449515878253645467143205765686438775361 : Int) * 20280675540598139905783626279708107032657777830532943701007751770261041 * 272705651971342789931281 := rfl
  have hBridge15 : (q11EdgeS002G035082P02LogP3 * (q11EdgeS002G035082P02LogY ^ 2)) = N3.frac (331252299858571772706797412155001876836721575449515878253645467143205765686438775361) (5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331252299858571772706797412155001876836721575449515878253645467143205765686438775361 : Int) * 5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521 = (331252299858571772706797412155001876836721575449515878253645467143205765686438775361 : Int) * 5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521 := rfl
  have hBridge19 : (q11EdgeS002G035082P02LogP3 * (q11EdgeS002G035082P02LogY ^ 2)) = q11EdgeS002G035082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 3 q11EdgeS002G035082P02LogP3 q11EdgeS002G035082P02LogP4 q11EdgeS002G035082P02LogP3_exact hBridge19
theorem q11EdgeS002G035082P02LogP5_exact : (q11EdgeS002G035082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P02LogP5 := by
  have hBridge1 : q11EdgeS002G035082P02LogP5 = N3.frac (251303552404904589458909208679626551761458744602087702447094369583816959511305712219604350917146707173201) (1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401) := rfl
  have hBridge2 : q11EdgeS002G035082P02LogP4 = N3.frac (331252299858571772706797412155001876836721575449515878253645467143205765686438775361) (5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521) := rfl
  have hBridge3 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt4 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge8 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge10 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge9.trans hBridge8
  have hInt11 : (5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331252299858571772706797412155001876836721575449515878253645467143205765686438775361 : Int) * (758646966412606599441 : Int) * (1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401 : Int) = (251303552404904589458909208679626551761458744602087702447094369583816959511305712219604350917146707173201 : Int) * 5530654845718080633691490212168348528982065619894019714862475189268841683805937899343821523521 * 272705651971342789931281 := rfl
  have hBridge15 : (q11EdgeS002G035082P02LogP4 * (q11EdgeS002G035082P02LogY ^ 2)) = N3.frac (251303552404904589458909208679626551761458744602087702447094369583816959511305712219604350917146707173201) (1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251303552404904589458909208679626551761458744602087702447094369583816959511305712219604350917146707173201 : Int) * 1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401 = (251303552404904589458909208679626551761458744602087702447094369583816959511305712219604350917146707173201 : Int) * 1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401 := rfl
  have hBridge19 : (q11EdgeS002G035082P02LogP4 * (q11EdgeS002G035082P02LogY ^ 2)) = q11EdgeS002G035082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 4 q11EdgeS002G035082P02LogP4 q11EdgeS002G035082P02LogP5 q11EdgeS002G035082P02LogP4_exact hBridge19
theorem q11EdgeS002G035082P02LogP6_exact : (q11EdgeS002G035082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P02LogP6 := by
  have hBridge1 : q11EdgeS002G035082P02LogP6 = N3.frac (190650677680692374497707873020954252301333585466650973943279240576385681077793299362815797656382178220211327543411066416780641) (411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681) := rfl
  have hBridge2 : q11EdgeS002G035082P02LogP5 = N3.frac (251303552404904589458909208679626551761458744602087702447094369583816959511305712219604350917146707173201) (1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401) := rfl
  have hBridge3 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hInt4 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge8 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge10 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge9.trans hBridge8
  have hInt11 : (1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (251303552404904589458909208679626551761458744602087702447094369583816959511305712219604350917146707173201 : Int) * (758646966412606599441 : Int) * (411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681 : Int) = (190650677680692374497707873020954252301333585466650973943279240576385681077793299362815797656382178220211327543411066416780641 : Int) * 1508240835530015449668089297301456926069596666141755933976223718776931661262774761191121327445512638584930692315160401 * 272705651971342789931281 := rfl
  have hBridge15 : (q11EdgeS002G035082P02LogP5 * (q11EdgeS002G035082P02LogY ^ 2)) = N3.frac (190650677680692374497707873020954252301333585466650973943279240576385681077793299362815797656382178220211327543411066416780641) (411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190650677680692374497707873020954252301333585466650973943279240576385681077793299362815797656382178220211327543411066416780641 : Int) * 411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681 = (190650677680692374497707873020954252301333585466650973943279240576385681077793299362815797656382178220211327543411066416780641 : Int) * 411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681 := rfl
  have hBridge19 : (q11EdgeS002G035082P02LogP5 * (q11EdgeS002G035082P02LogY ^ 2)) = q11EdgeS002G035082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02LogY ^ 2) 5 q11EdgeS002G035082P02LogP5 q11EdgeS002G035082P02LogP6 q11EdgeS002G035082P02LogP5_exact hBridge19
def q11EdgeS002G035082P02LogPositive : QI := ⟨((704076912485 : Rat) / 549755813888), ((352038456243 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082P02LogPositive_exact : logPos q11EdgeS002G035082P02LogArgument q11EdgeS002G035082P02LogK = q11EdgeS002G035082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P02LogArgument q11EdgeS002G035082P02LogK q11EdgeS002G035082P02LogDown q11EdgeS002G035082P02LogUp q11EdgeS002G035082P02LogY q11EdgeS002G035082P02LogH0 q11EdgeS002G035082P02LogP6 q11EdgeS002G035082P02LogPositive
    q11EdgeS002G035082P02LogDown_exact q11EdgeS002G035082P02LogUp_exact q11EdgeS002G035082P02LogY_exact q11EdgeS002G035082P02LogH0_exact q11EdgeS002G035082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P02LogDown = N3.frac (247334360215) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G035082P02LogUp = N3.frac (989337440861) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P02LogY = N3.frac (-27543546729) (522212267159) := rfl
  have hBridge7 : q11EdgeS002G035082P02LogH0 = N3.frac (581212085110739312409147759989599075418667039563645879956556994905346895837487324041276924444467193618553129590813186252) (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385) := rfl
  have hBridge8 : q11EdgeS002G035082P02LogP6 = N3.frac (190650677680692374497707873020954252301333585466650973943279240576385681077793299362815797656382178220211327543411066416780641) (411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (247334360215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247334360214 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (522212267159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522212267158 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27543546729 : Int) * 1 < (0 : Int) * 522212267159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27543546728 rfl
  have hBridge16 : q11EdgeS002G035082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082P02LogY) = N3.frac (27543546729) (522212267159) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27543546729) (522212267159))
  have hInt18 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27543546729 : Int) * (581212085110739312409147759989599075418667039563645879956556994905346895837487324041276924444467193618553129590813186252 : Int) * (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 : Int) = (-16008642225707173391078690894339198687769250843113372064191752079127237157454927699676076093265584512940108726253755644641342369708 : Int) * 522212267159 * 580672721679055948122214379461060916536794716464576034580846131729118689586168283058581711066522365855198316541336754385 := rfl
  have hBridge22 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0) = N3.frac (-16008642225707173391078690894339198687769250843113372064191752079127237157454927699676076093265584512940108726253755644641342369708) (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16008642225707173391078690894339198687769250843113372064191752079127237157454927699676076093265584512940108726253755644641342369708 : Int) * (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 : Int) = (-32017284451414346782157381788678397375538501686226744128383504158254474314909855399352152186531169025880217452507511289282684739416 : Int) * 1 * 303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) = N3.frac (-32017284451414346782157381788678397375538501686226744128383504158254474314909855399352152186531169025880217452507511289282684739416) (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214788934513661695396600219604053926625107804020293111979797150524538613125994247365207374238316849416379587191434260744128030243376581389602336057012279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27543546729 : Int) * (190650677680692374497707873020954252301333585466650973943279240576385681077793299362815797656382178220211327543411066416780641 : Int) * (214788934513661695396600219604053926625107804020293111979797150524538613125994247365207374238316849416379587191434260744128030243376581389602336057012279 : Int) = (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289 : Int) * 522212267159 * 411305800383015654313805559393645654596463443359624151620354238857629687101224543076680869867663585749166396080306561943247661959653282403681 := rfl
  have hBridge32 : ((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) = N3.frac (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289) (214788934513661695396600219604053926625107804020293111979797150524538613125994247365207374238316849416379587191434260744128030243376581389602336057012279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (522212267159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27543546729 : Int) * (-27543546729 : Int) * (272705651971342789931281 : Int) = (758646966412606599441 : Int) * 522212267159 * 522212267159 := rfl
  have hBridge37 : (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) = N3.frac (758646966412606599441) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082P02LogY ^ 2) = (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogY) := pow_two q11EdgeS002G035082P02LogY
  have hBridge39 : (q11EdgeS002G035082P02LogY ^ 2) = N3.frac (758646966412606599441) (272705651971342789931281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 272705651971342789931281 - (758646966412606599441 : Int) * 1) * (272705651971342789931281 : Int) = (271947005004930183331840 : Int) * 1 * 272705651971342789931281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2)) = N3.frac (271947005004930183331840) (272705651971342789931281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (214788934513661695396600219604053926625107804020293111979797150524538613125994247365207374238316849416379587191434260744128030243376581389602336057012279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (272705651971342789931281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (214191407574231379087441882749338034993630757419860390753568684532137513655433639166389998193932929719599432451348114286404923523965656384744104457666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (271947005004930183331840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289 : Int) * 272705651971342789931281 * (214191407574231379087441882749338034993630757419860390753568684532137513655433639166389998193932929719599432451348114286404923523965656384744104457666560 : Int) = (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289 : Int) * 214788934513661695396600219604053926625107804020293111979797150524538613125994247365207374238316849416379587191434260744128030243376581389602336057012279 * (271947005004930183331840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))) = N3.frac (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289) (214191407574231379087441882749338034993630757419860390753568684532137513655433639166389998193932929719599432451348114286404923523965656384744104457666560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (214191407574231379087441882749338034993630757419860390753568684532137513655433639166389998193932929719599432451348114286404923523965656384744104457666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289 : Int) * (107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280 : Int) = (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289 : Int) * 1 * 214191407574231379087441882749338034993630757419860390753568684532137513655433639166389998193932929719599432451348114286404923523965656384744104457666560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2)))) = N3.frac (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289) (107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G035082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G035082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G035082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((989337440861 : Int) * 274877906944 - (247334360215 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G035082P02LogUp - q11EdgeS002G035082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (989337440860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (247334360215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (989337440860 : Int) = (1 : Int) * 1099511627776 * (247334360215 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082P02LogUp - q11EdgeS002G035082P02LogDown) / q11EdgeS002G035082P02LogDown) = N3.frac (1) (989337440860) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32017284451414346782157381788678397375538501686226744128383504158254474314909855399352152186531169025880217452507511289282684739416 : Int) * 107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280 - (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289 : Int) * 303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215) * (8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560 : Int) = (-870700461495305474699303462941564063740793523248589695201163051956554565288973145936353023308531876933955238637600415901436129645617137767872914413223797 : Int) * 303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 * 107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) = N3.frac (-870700461495305474699303462941564063740793523248589695201163051956554565288973145936353023308531876933955238637600415901436129645617137767872914413223797) (8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-870700461495305474699303462941564063740793523248589695201163051956554565288973145936353023308531876933955238637600415901436129645617137767872914413223797 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560) * (786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 : Int) = (1007194008688309511731710459223695195293330720161784711607149051002181718905873331311758086582242750832211708052615278055906538170825887447726236202737582990416647015579 : Int) * 8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) + ((q11EdgeS002G035082P02LogK : Rat) * L2.lo)) = N3.frac (1007194008688309511731710459223695195293330720161784711607149051002181718905873331311758086582242750832211708052615278055906538170825887447726236202737582990416647015579) (786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32017284451414346782157381788678397375538501686226744128383504158254474314909855399352152186531169025880217452507511289282684739416 : Int) * 107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280 + (5251195849613667758051584703943851844433037400317816371940073158311311900692690825202802847767971210891196752447067483906320175126073289 : Int) * 303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215) * (8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560 : Int) = (-870700461495304666015142622436729323796749115895405652513403403012833286517706765994320316634144795702316682370033938657136252797224616194565944997937291 : Int) * 303234418465406815835705859909790945784086043527938836130201642726798235745792102583720406147102124539023562786611598047885584742215 * 107095703787115689543720941374669017496815378709930195376784342266068756827716819583194999096966464859799716225674057143202461761982828192372052228833280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) = N3.frac (-870700461495304666015142622436729323796749115895405652513403403012833286517706765994320316634144795702316682370033938657136252797224616194565944997937291) (8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (989337440860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1649273838321581618973302497169902869450956832132925008802478870897458855146839021581202986093283558840915629875380480005317911134535554162529604324032512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-870700461495304666015142622436729323796749115895405652513403403012833286517706765994320316634144795702316682370033938657136252797224616194565944997937291 : Int) * 989337440860 + (1 : Int) * 8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560) * (1649273838321581618973302497169902869450956832132925008802478870897458855146839021581202986093283558840915629875380480005317911134535554162529604324032512 : Int) = (-174140092297393884357805483487218054740293042862486495450901442505328232659193097601656159006557399145058996006720739375661619275899366722538596979618639 : Int) * 8246369191607908094866512485849514347254784160664625044012394354487294275734195107906014930466417794204578149376902400026589555672677770812648021620162560 * 989337440860 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) + ((q11EdgeS002G035082P02LogUp - q11EdgeS002G035082P02LogDown) / q11EdgeS002G035082P02LogDown)) = N3.frac (-174140092297393884357805483487218054740293042862486495450901442505328232659193097601656159006557399145058996006720739375661619275899366722538596979618639) (1649273838321581618973302497169902869450956832132925008802478870897458855146839021581202986093283558840915629875380480005317911134535554162529604324032512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1649273838321581618973302497169902869450956832132925008802478870897458855146839021581202986093283558840915629875380480005317911134535554162529604324032512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-174140092297393884357805483487218054740293042862486495450901442505328232659193097601656159006557399145058996006720739375661619275899366722538596979618639 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1649273838321581618973302497169902869450956832132925008802478870897458855146839021581202986093283558840915629875380480005317911134535554162529604324032512) * (786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 : Int) = (1007194008689104499689356713180364965174489676108502569601339782789981807033108023564589242056639768447002842740509103073028538823603951122198387828034743858262687363941 : Int) * 1649273838321581618973302497169902869450956832132925008802478870897458855146839021581202986093283558840915629875380480005317911134535554162529604324032512 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) + ((q11EdgeS002G035082P02LogUp - q11EdgeS002G035082P02LogDown) / q11EdgeS002G035082P02LogDown)) + ((q11EdgeS002G035082P02LogK : Rat) * L2.hi)) = N3.frac (1007194008689104499689356713180364965174489676108502569601339782789981807033108023564589242056639768447002842740509103073028538823603951122198387828034743858262687363941) (786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1408153824970 : Int) * 786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 ≤ (1007194008688309511731710459223695195293330720161784711607149051002181718905873331311758086582242750832211708052615278055906538170825887447726236202737582990416647015579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174758026501753841221513454684828158043724268637708091265491924380485027067188884283599628664265405504572159134751509184490467786008027472468452844897368547278721122304 rfl
  have hInt115 : (1007194008688309511731710459223695195293330720161784711607149051002181718905873331311758086582242750832211708052615278055906538170825887447726236202737582990416647015579 : Int) * 1099511627776 < ((1408153824970 : Int)+1) * 786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611677023662269376443826252293923439098951527934464554686007476186311683494009837402383545704251306131454046822365800388357809846960662523549768211102631452721278877695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) + ((q11EdgeS002G035082P02LogK : Rat) * L2.lo))) = N3.frac (1408153824970) 1099511627776 := root129_rdn_cert (1408153824970 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1408153824972 : Int)-1) * 786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 < (1007194008689104499689356713180364965174489676108502569601339782789981807033108023564589242056639768447002842740509103073028538823603951122198387828034743858262687363941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262421479711681057042833001830498287277475639866201305130694038665756192994790462738814784014494128808743218812356208129385557337290548588015597305626010930955436425215 rfl
  have hInt119 : (1007194008689104499689356713180364965174489676108502569601339782789981807033108023564589242056639768447002842740509103073028538823603951122198387828034743858262687363941 : Int) * 1099511627776 ≤ (1408153824972 : Int) * 786435050164023217665339706978751597142675796572172645951499400566796710561198721685983174368516711636026205957117309572848277632968689996018221056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524013570452342160622506705148253309865200156705971340820805361901040517566408258947168390354022582827282987144761101443462720295678141408002623750373989069044563574784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) + ((q11EdgeS002G035082P02LogUp - q11EdgeS002G035082P02LogDown) / q11EdgeS002G035082P02LogDown)) + ((q11EdgeS002G035082P02LogK : Rat) * L2.hi))) = N3.frac (1408153824972) 1099511627776 := root129_rup_cert (1408153824972 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082P02LogPositive.lo = N3.frac (704076912485) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G035082P02LogPositive.hi = N3.frac (352038456243) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1408153824970 : Int) * 549755813888 = (704076912485 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) + ((q11EdgeS002G035082P02LogK : Rat) * L2.lo))) = q11EdgeS002G035082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1408153824972 : Int) * 274877906944 = (352038456243 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082P02LogY * q11EdgeS002G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P02LogY) * q11EdgeS002G035082P02LogP6) / ((1 : Rat) - (q11EdgeS002G035082P02LogY ^ 2))))) + ((q11EdgeS002G035082P02LogUp - q11EdgeS002G035082P02LogDown) / q11EdgeS002G035082P02LogDown)) + ((q11EdgeS002G035082P02LogK : Rat) * L2.hi))) = q11EdgeS002G035082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082P02LogValue : QI := ⟨((704076912485 : Rat) / 549755813888), ((352038456243 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082P02LogValue_exact : logI q11EdgeS002G035082P02LogArgument = q11EdgeS002G035082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P02LogArgument q11EdgeS002G035082P02LogK q11EdgeS002G035082P02LogPositive q11EdgeS002G035082P02LogValue q11EdgeS002G035082P02LogK_exact q11EdgeS002G035082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P02LogArgument = N3.frac (91405010053527305433662252298077339476170601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (91405010053527305433662252298077339476170601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91405010053527305433662252298077339476170600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P02LogPositive.lo = N3.frac (704076912485) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G035082P02LogPositive.hi = N3.frac (352038456243) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G035082P02LogValue.lo = N3.frac (704076912485) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G035082P02LogValue.hi = N3.frac (352038456243) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (704076912485 : Int) * 549755813888 = (704076912485 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G035082P02LogPositive.lo = q11EdgeS002G035082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (352038456243 : Int) * 274877906944 = (352038456243 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G035082P02LogPositive.hi = q11EdgeS002G035082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P02AtanMagnitude : Rat := ((9506352968291126040301 : Rat) / 1016987362650000000000)
def q11EdgeS002G035082P02AtanReduced : Rat := ((1016987362650000000000 : Rat) / 9506352968291126040301)
def q11EdgeS002G035082P02AtanRatio : Rat := ((1016987362650000000000 : Rat) / 9506352968291126040301)
def q11EdgeS002G035082P02AtanDown : Rat := ((29406372619 : Rat) / 274877906944)
def q11EdgeS002G035082P02AtanUp : Rat := ((117625490477 : Rat) / 1099511627776)
def q11EdgeS002G035082P02AtanIndex : Nat := 0
theorem q11EdgeS002G035082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P02AtanArgument = q11EdgeS002G035082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P02AtanArgument = N3.frac (9506352968291126040301) (1016987362650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (0 : Int) * 1016987362650000000000 ≤ (9506352968291126040301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9506352968291126040301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P02AtanMagnitude = N3.frac (9506352968291126040301) (1016987362650000000000) := rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9506352968291126040301 : Int) * 1016987362650000000000 = (9506352968291126040301 : Int) * 1016987362650000000000 := rfl
  have hBridge11 : q11EdgeS002G035082P02AtanArgument = q11EdgeS002G035082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P02AtanMagnitude = q11EdgeS002G035082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P02AtanMagnitude = N3.frac (9506352968291126040301) (1016987362650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (1 : Int) * 1016987362650000000000 < (9506352968291126040301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8489365605641126040300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1016987362650000000000 * (9506352968291126040301 : Int) = (1016987362650000000000 : Int) * 1 * (9506352968291126040301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P02AtanMagnitude) = N3.frac (1016987362650000000000) (9506352968291126040301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P02AtanReduced = N3.frac (1016987362650000000000) (9506352968291126040301) := rfl
  have hInt14 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1016987362650000000000 : Int) * 9506352968291126040301 = (1016987362650000000000 : Int) * 9506352968291126040301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P02AtanMagnitude) = q11EdgeS002G035082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P02AtanIndex_exact : atIdx q11EdgeS002G035082P02AtanReduced = q11EdgeS002G035082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P02AtanReduced = N3.frac (1016987362650000000000) (9506352968291126040301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9506352968291126040301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9506352968291126040300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1016987362650000000000 : Int) * 8 < (1 : Int) * 9506352968291126040301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1370454067091126040300 rfl
  have hBridge13 : q11EdgeS002G035082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082P02AtanIndex]
theorem q11EdgeS002G035082P02AtanRatio_exact : (q11EdgeS002G035082P02AtanReduced - (q11EdgeS002G035082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P02AtanReduced * ((q11EdgeS002G035082P02AtanIndex : Rat) / 4)) = q11EdgeS002G035082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P02AtanReduced = N3.frac (1016987362650000000000) (9506352968291126040301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1016987362650000000000 : Int) * 1 - (0 : Int) * 9506352968291126040301) * (9506352968291126040301 : Int) = (1016987362650000000000 : Int) * 9506352968291126040301 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082P02AtanReduced - ((q11EdgeS002G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1016987362650000000000) (9506352968291126040301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1016987362650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9506352968291126040301 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082P02AtanReduced * ((q11EdgeS002G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P02AtanReduced * ((q11EdgeS002G035082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1016987362650000000000 : Int) * 1 * (9506352968291126040301 : Int) = (1016987362650000000000 : Int) * 9506352968291126040301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P02AtanReduced - ((q11EdgeS002G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P02AtanReduced * ((q11EdgeS002G035082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1016987362650000000000) (9506352968291126040301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P02AtanRatio = N3.frac (1016987362650000000000) (9506352968291126040301) := rfl
  have hInt35 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9506352968291126040301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1016987362650000000000 : Int) * 9506352968291126040301 = (1016987362650000000000 : Int) * 9506352968291126040301 := rfl
  have hBridge38 : ((q11EdgeS002G035082P02AtanReduced - ((q11EdgeS002G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P02AtanReduced * ((q11EdgeS002G035082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P02AtanDown_exact : rdn q11EdgeS002G035082P02AtanRatio = q11EdgeS002G035082P02AtanDown := by
  have hBridge1 : q11EdgeS002G035082P02AtanRatio = N3.frac (1016987362650000000000) (9506352968291126040301) := rfl
  have hInt2 : 0 < (9506352968291126040301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117625490476 : Int) * 9506352968291126040301 ≤ (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1700548917659132326724 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 < ((117625490476 : Int)+1) * 9506352968291126040301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7805804050631993713576 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P02AtanRatio) = N3.frac (117625490476) 1099511627776 := root129_rdn_cert (117625490476 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117625490476 : Int) * 274877906944 = (29406372619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P02AtanRatio) = q11EdgeS002G035082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P02AtanUp_exact : rup q11EdgeS002G035082P02AtanRatio = q11EdgeS002G035082P02AtanUp := by
  have hBridge1 : q11EdgeS002G035082P02AtanRatio = N3.frac (1016987362650000000000) (9506352968291126040301) := rfl
  have hInt2 : 0 < (9506352968291126040301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117625490477 : Int)-1) * 9506352968291126040301 < (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1700548917659132326723 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 ≤ (117625490477 : Int) * 9506352968291126040301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7805804050631993713577 rfl
  have hBridge5 : (rup q11EdgeS002G035082P02AtanRatio) = N3.frac (117625490477) 1099511627776 := root129_rup_cert (117625490477 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P02AtanUp = N3.frac (117625490477) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117625490477 : Int) * 1099511627776 = (117625490477 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P02AtanRatio) = q11EdgeS002G035082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P02AtanH0 : Rat := ((8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G035082P02AtanH1 : Rat := ((37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G035082P02AtanH2 : Rat := ((296509739770673424600827700715942700885086737757424589929386338744808333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G035082P02AtanH3 : Rat := ((560206207277160757586373656166037184620015333135 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G035082P02AtanH4 : Rat := ((823353888229590301338047 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G035082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P02AtanP1 : Rat := ((864734750607472919161 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G035082P02AtanP2 : Rat := ((747766188908168386133938437013986840943921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G035082P02AtanP3 : Rat := ((646619408878205471967375549729198474873679608409794286567370281 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G035082P02AtanP4 : Rat := ((559154273274246569147744222518376389820245938326604622392400398502544544890266854241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G035082P02AtanP5 : Rat := ((483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G035082P02AtanP6 : Rat := ((418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G035082P02AtanH6_exact : hsum (-q11EdgeS002G035082P02AtanDown ^ 2) 6 0 = q11EdgeS002G035082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge8 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (-864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P02AtanH5_exact : hsum (-q11EdgeS002G035082P02AtanDown ^ 2) 5 1 = q11EdgeS002G035082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge8 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (-864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-864734750607472919161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH6)) = q11EdgeS002G035082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P02AtanDown ^ 2) 5 0 q11EdgeS002G035082P02AtanH6 q11EdgeS002G035082P02AtanH5 q11EdgeS002G035082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3c833acf92c191fd : q11EdgeS002G035082P02AtanH4 = N3.frac (823353888229590301338047) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanH4_exact : hsum (-q11EdgeS002G035082P02AtanDown ^ 2) 4 2 = q11EdgeS002G035082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge8 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (-864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P02AtanH4 = N3.frac (823353888229590301338047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3c833acf92c191fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-864734750607472919161 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-864734750607472919161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH5) = N3.frac (-864734750607472919161) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-864734750607472919161 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823353888229590301338047 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH5)) = N3.frac (823353888229590301338047) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823353888229590301338047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823353888229590301338047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH5)) = q11EdgeS002G035082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P02AtanDown ^ 2) 4 1 q11EdgeS002G035082P02AtanH5 q11EdgeS002G035082P02AtanH4 q11EdgeS002G035082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9ddae9135b7e627 : q11EdgeS002G035082P02AtanH3 = N3.frac (560206207277160757586373656166037184620015333135) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanH3_exact : hsum (-q11EdgeS002G035082P02AtanDown ^ 2) 3 3 = q11EdgeS002G035082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge8 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (-864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P02AtanH3 = N3.frac (560206207277160757586373656166037184620015333135) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b9ddae9135b7e627
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P02AtanH4 = N3.frac (823353888229590301338047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3c833acf92c191fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-864734750607472919161 : Int) * (823353888229590301338047 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-711982719199907901815369676566127055364618567 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH4) = N3.frac (-711982719199907901815369676566127055364618567) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-711982719199907901815369676566127055364618567 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560206207277160757586373656166037184620015333135 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH4)) = N3.frac (560206207277160757586373656166037184620015333135) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560206207277160757586373656166037184620015333135 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560206207277160757586373656166037184620015333135 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH4)) = q11EdgeS002G035082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P02AtanDown ^ 2) 3 2 q11EdgeS002G035082P02AtanH4 q11EdgeS002G035082P02AtanH3 q11EdgeS002G035082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e15834bf3e7c49d9 : q11EdgeS002G035082P02AtanH2 = N3.frac (296509739770673424600827700715942700885086737757424589929386338744808333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanH2_exact : hsum (-q11EdgeS002G035082P02AtanDown ^ 2) 2 4 = q11EdgeS002G035082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge8 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (-864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P02AtanH2 = N3.frac (296509739770673424600827700715942700885086737757424589929386338744808333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e15834bf3e7c49d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P02AtanH3 = N3.frac (560206207277160757586373656166037184620015333135) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b9ddae9135b7e627
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-864734750607472919161 : Int) * (560206207277160757586373656166037184620015333135 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-484429774938573888488032513786192804840383919941055548218098339699735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH3) = N3.frac (-484429774938573888488032513786192804840383919941055548218098339699735) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-484429774938573888488032513786192804840383919941055548218098339699735 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296509739770673424600827700715942700885086737757424589929386338744808333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH3)) = N3.frac (296509739770673424600827700715942700885086737757424589929386338744808333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296509739770673424600827700715942700885086737757424589929386338744808333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296509739770673424600827700715942700885086737757424589929386338744808333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH3)) = q11EdgeS002G035082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P02AtanDown ^ 2) 2 3 q11EdgeS002G035082P02AtanH3 q11EdgeS002G035082P02AtanH2 q11EdgeS002G035082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e3ca087b659159ec : q11EdgeS002G035082P02AtanH1 = N3.frac (37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanH1_exact : hsum (-q11EdgeS002G035082P02AtanDown ^ 2) 1 5 = q11EdgeS002G035082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge8 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (-864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P02AtanH1 = N3.frac (37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e3ca087b659159ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P02AtanH2 = N3.frac (296509739770673424600827700715942700885086737757424589929386338744808333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e15834bf3e7c49d9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-864734750607472919161 : Int) * (296509739770673424600827700715942700885086737757424589929386338744808333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-256402275873279978332000035512745166994895621061656412412629607633634829689334464680948168613 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH2) = N3.frac (-256402275873279978332000035512745166994895621061656412412629607633634829689334464680948168613) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-256402275873279978332000035512745166994895621061656412412629607633634829689334464680948168613 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH2)) = N3.frac (37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH2)) = q11EdgeS002G035082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P02AtanDown ^ 2) 1 4 q11EdgeS002G035082P02AtanH2 q11EdgeS002G035082P02AtanH1 q11EdgeS002G035082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ac5d9166782e146 : q11EdgeS002G035082P02AtanH0 = N3.frac (8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanH0_exact : hsum (-q11EdgeS002G035082P02AtanDown ^ 2) 0 6 = q11EdgeS002G035082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge8 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (-864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P02AtanH0 = N3.frac (8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9ac5d9166782e146
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P02AtanH1 = N3.frac (37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e3ca087b659159ec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-864734750607472919161 : Int) * (37388022566788022895908876286292563249236240293884845499343245896435331589937127865588235339867 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-32330722369998010492192102514277598030072840108571204496701886537108046646627989945565582766526057838577669451491587 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH1) = N3.frac (-32330722369998010492192102514277598030072840108571204496701886537108046646627989945565582766526057838577669451491587) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-32330722369998010492192102514277598030072840108571204496701886537108046646627989945565582766526057838577669451491587 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH1)) = N3.frac (8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P02AtanDown ^ 2)) * q11EdgeS002G035082P02AtanH1)) = q11EdgeS002G035082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P02AtanDown ^ 2) 0 5 q11EdgeS002G035082P02AtanH1 q11EdgeS002G035082P02AtanH0 q11EdgeS002G035082P02AtanH1_exact hBridge33
theorem q11EdgeS002G035082P02AtanP0_exact : (q11EdgeS002G035082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf5c3baf76a0313c : q11EdgeS002G035082P02AtanP1 = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanP1_exact : (q11EdgeS002G035082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P02AtanP1 = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cf5c3baf76a0313c
  have hBridge2 : q11EdgeS002G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge10 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (864734750607472919161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P02AtanP0 * (q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (864734750607472919161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (864734750607472919161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P02AtanP0 * (q11EdgeS002G035082P02AtanDown ^ 2)) = q11EdgeS002G035082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02AtanDown ^ 2) 0 q11EdgeS002G035082P02AtanP0 q11EdgeS002G035082P02AtanP1 q11EdgeS002G035082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab7bb4fbab7afffb : q11EdgeS002G035082P02AtanP2 = N3.frac (747766188908168386133938437013986840943921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanP2_exact : (q11EdgeS002G035082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P02AtanP2 = N3.frac (747766188908168386133938437013986840943921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ab7bb4fbab7afffb
  have hBridge2 : q11EdgeS002G035082P02AtanP1 = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cf5c3baf76a0313c
  have hBridge3 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge10 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (864734750607472919161 : Int) * (864734750607472919161 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (747766188908168386133938437013986840943921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P02AtanP1 * (q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (747766188908168386133938437013986840943921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (747766188908168386133938437013986840943921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (747766188908168386133938437013986840943921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P02AtanP1 * (q11EdgeS002G035082P02AtanDown ^ 2)) = q11EdgeS002G035082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02AtanDown ^ 2) 1 q11EdgeS002G035082P02AtanP1 q11EdgeS002G035082P02AtanP2 q11EdgeS002G035082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ebeaa4cee9a0bafe : q11EdgeS002G035082P02AtanP3 = N3.frac (646619408878205471967375549729198474873679608409794286567370281) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanP3_exact : (q11EdgeS002G035082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P02AtanP3 = N3.frac (646619408878205471967375549729198474873679608409794286567370281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ebeaa4cee9a0bafe
  have hBridge2 : q11EdgeS002G035082P02AtanP2 = N3.frac (747766188908168386133938437013986840943921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ab7bb4fbab7afffb
  have hBridge3 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge10 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (747766188908168386133938437013986840943921 : Int) * (864734750607472919161 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (646619408878205471967375549729198474873679608409794286567370281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P02AtanP2 * (q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (646619408878205471967375549729198474873679608409794286567370281) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646619408878205471967375549729198474873679608409794286567370281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (646619408878205471967375549729198474873679608409794286567370281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P02AtanP2 * (q11EdgeS002G035082P02AtanDown ^ 2)) = q11EdgeS002G035082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02AtanDown ^ 2) 2 q11EdgeS002G035082P02AtanP2 q11EdgeS002G035082P02AtanP3 q11EdgeS002G035082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34968e907859859b : q11EdgeS002G035082P02AtanP4 = N3.frac (559154273274246569147744222518376389820245938326604622392400398502544544890266854241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanP4_exact : (q11EdgeS002G035082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P02AtanP4 = N3.frac (559154273274246569147744222518376389820245938326604622392400398502544544890266854241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34968e907859859b
  have hBridge2 : q11EdgeS002G035082P02AtanP3 = N3.frac (646619408878205471967375549729198474873679608409794286567370281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ebeaa4cee9a0bafe
  have hBridge3 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge10 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (646619408878205471967375549729198474873679608409794286567370281 : Int) * (864734750607472919161 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (559154273274246569147744222518376389820245938326604622392400398502544544890266854241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P02AtanP3 * (q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (559154273274246569147744222518376389820245938326604622392400398502544544890266854241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (559154273274246569147744222518376389820245938326604622392400398502544544890266854241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (559154273274246569147744222518376389820245938326604622392400398502544544890266854241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P02AtanP3 * (q11EdgeS002G035082P02AtanDown ^ 2)) = q11EdgeS002G035082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02AtanDown ^ 2) 3 q11EdgeS002G035082P02AtanP3 q11EdgeS002G035082P02AtanP4 q11EdgeS002G035082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d8dc55e6adedb561 : q11EdgeS002G035082P02AtanP5 = N3.frac (483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanP5_exact : (q11EdgeS002G035082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P02AtanP5 = N3.frac (483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d8dc55e6adedb561
  have hBridge2 : q11EdgeS002G035082P02AtanP4 = N3.frac (559154273274246569147744222518376389820245938326604622392400398502544544890266854241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34968e907859859b
  have hBridge3 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge10 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (559154273274246569147744222518376389820245938326604622392400398502544544890266854241 : Int) * (864734750607472919161 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P02AtanP4 * (q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P02AtanP4 * (q11EdgeS002G035082P02AtanDown ^ 2)) = q11EdgeS002G035082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02AtanDown ^ 2) 4 q11EdgeS002G035082P02AtanP4 q11EdgeS002G035082P02AtanP5 q11EdgeS002G035082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2c64a9a824202fab : q11EdgeS002G035082P02AtanP6 = N3.frac (418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanP6_exact : (q11EdgeS002G035082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P02AtanP6 = N3.frac (418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2c64a9a824202fab
  have hBridge2 : q11EdgeS002G035082P02AtanP5 = N3.frac (483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d8dc55e6adedb561
  have hBridge3 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29406372619 : Int) * (29406372619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (864734750607472919161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P02AtanDown ^ 2) = (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanDown) := pow_two q11EdgeS002G035082P02AtanDown
  have hBridge10 : (q11EdgeS002G035082P02AtanDown ^ 2) = N3.frac (864734750607472919161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483520131050908367057586402206441800608523372907617150707552841893185809089829113406304187112060763011801 : Int) * (864734750607472919161 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P02AtanP5 * (q11EdgeS002G035082P02AtanDown ^ 2)) = N3.frac (418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P02AtanP5 * (q11EdgeS002G035082P02AtanDown ^ 2)) = q11EdgeS002G035082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P02AtanDown ^ 2) 5 q11EdgeS002G035082P02AtanP5 q11EdgeS002G035082P02AtanP6 q11EdgeS002G035082P02AtanP5_exact hBridge19
def q11EdgeS002G035082P02AtanSeries : QI := ⟨((18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Rat) / (3465 * 2 ^ 494)), ((18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS002G035082P02AtanShifted : QI := ⟨((18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Rat) / (3465 * 2 ^ 494)), ((18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS002G035082P02AtanPositive : QI := ⟨((4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101 : Rat) / (66089630126953125 * 2 ^ 494)), ((4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS002G035082P02AtanValue : QI := ⟨((804964503807 : Rat) / 549755813888), ((3144392593 : Rat) / 2147483648)⟩
private theorem root158SharedFracBridge_a1a25571fb31cff8 : q11EdgeS002G035082P02AtanSeries.lo = N3.frac (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_578c73b4bdd891cf : q11EdgeS002G035082P02AtanSeries.hi = N3.frac (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanSeries_exact : atser q11EdgeS002G035082P02AtanRatio = q11EdgeS002G035082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P02AtanRatio q11EdgeS002G035082P02AtanDown q11EdgeS002G035082P02AtanUp q11EdgeS002G035082P02AtanH0 q11EdgeS002G035082P02AtanP6 q11EdgeS002G035082P02AtanSeries
    q11EdgeS002G035082P02AtanDown_exact q11EdgeS002G035082P02AtanUp_exact q11EdgeS002G035082P02AtanH0_exact q11EdgeS002G035082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P02AtanDown = N3.frac (29406372619) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G035082P02AtanUp = N3.frac (117625490477) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P02AtanH0 = N3.frac (8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9ac5d9166782e146
  have hBridge7 : q11EdgeS002G035082P02AtanP6 = N3.frac (418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2c64a9a824202fab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (29406372619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29406372619 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (29406372619 : Int) * (8500666244536681393916987519173073766632508195651602089530850403819856074493236683088836453056988485623607704699328253 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (249973759096601026083207254942775813933169384839902366549063185870673308677498739498269940617744105050240332747467763966712304607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanH0) = N3.frac (249973759096601026083207254942775813933169384839902366549063185870673308677498739498269940617744105050240332747467763966712304607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29406372619 : Int) * (418116659937999869543054797552578598778087958714937889430696000759199958802356183126100239661873210693119690721937767762018961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (12295294300348533601356458640366735519953352606328551978040468374838140880871534896164703911842246201175772884935339116539015282909228859 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanP6) = N3.frac (12295294300348533601356458640366735519953352606328551978040468374838140880871534896164703911842246201175772884935339116539015282909228859) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12295294300348533601356458640366735519953352606328551978040468374838140880871534896164703911842246201175772884935339116539015282909228859 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (945791869257579507796650664643595039996411738948350152156959105756780067759348838166515685526326630859674837302718393579924252531479143 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanP6) / (13 : Rat)) = N3.frac (945791869257579507796650664643595039996411738948350152156959105756780067759348838166515685526326630859674837302718393579924252531479143) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((249973759096601026083207254942775813933169384839902366549063185870673308677498739498269940617744105050240332747467763966712304607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (945791869257579507796650664643595039996411738948350152156959105756780067759348838166515685526326630859674837302718393579924252531479143 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanH0) - ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanP6) / (13 : Rat))) = N3.frac (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((249973759096601026083207254942775813933169384839902366549063185870673308677498739498269940617744105050240332747467763966712304607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (945791869257579507796650664643595039996411738948350152156959105756780067759348838166515685526326630859674837302718393579924252531479143 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (18887483224878793470428604825576546992313558312107112300842428093455460599553736080504805776029986728420799536128397028034762741806135131047136139990047 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanH0) + ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanP6) / (13 : Rat))) = N3.frac (18887483224878793470428604825576546992313558312107112300842428093455460599553736080504805776029986728420799536128397028034762741806135131047136139990047) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((117625490477 : Int) * 274877906944 - (29406372619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G035082P02AtanUp - q11EdgeS002G035082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((18887483224878793470428604825576546992313558312107112300842428093455460599553736080504805776029986728420799536128397028034762741806135131047136139990047 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanH0) + ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P02AtanUp - q11EdgeS002G035082P02AtanDown)) = N3.frac (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082P02AtanSeries.lo = N3.frac (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1a25571fb31cff8
  have hBridge52 : q11EdgeS002G035082P02AtanSeries.hi = N3.frac (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_578c73b4bdd891cf
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanH0) - ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanP6) / (13 : Rat))) = q11EdgeS002G035082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanH0) + ((q11EdgeS002G035082P02AtanDown * q11EdgeS002G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P02AtanUp - q11EdgeS002G035082P02AtanDown)) = q11EdgeS002G035082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a6b08a98becf8364 : q11EdgeS002G035082P02AtanShifted.lo = N3.frac (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8353bf6c4fb10ea0 : q11EdgeS002G035082P02AtanShifted.hi = N3.frac (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanShifted_exact : atanS q11EdgeS002G035082P02AtanReduced = q11EdgeS002G035082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P02AtanReduced q11EdgeS002G035082P02AtanRatio q11EdgeS002G035082P02AtanIndex q11EdgeS002G035082P02AtanSeries q11EdgeS002G035082P02AtanShifted
    q11EdgeS002G035082P02AtanIndex_exact q11EdgeS002G035082P02AtanRatio_exact q11EdgeS002G035082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P02AtanSeries.lo = N3.frac (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1a25571fb31cff8
  have hBridge5 : q11EdgeS002G035082P02AtanSeries.hi = N3.frac (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_578c73b4bdd891cf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082P02AtanSeries.lo) = N3.frac (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082P02AtanSeries.hi) = N3.frac (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082P02AtanShifted.lo = N3.frac (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6b08a98becf8364
  have hBridge17 : q11EdgeS002G035082P02AtanShifted.hi = N3.frac (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8353bf6c4fb10ea0
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082P02AtanSeries.lo) = q11EdgeS002G035082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082P02AtanSeries.hi) = q11EdgeS002G035082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d7181e6dba1d9f27 : q11EdgeS002G035082P02AtanPositive.lo = N3.frac (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fc2c7e1e3486a61 : q11EdgeS002G035082P02AtanPositive.hi = N3.frac (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P02AtanPositive_exact : atanP q11EdgeS002G035082P02AtanMagnitude = q11EdgeS002G035082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P02AtanMagnitude q11EdgeS002G035082P02AtanReduced q11EdgeS002G035082P02AtanShifted q11EdgeS002G035082P02AtanPositive
    q11EdgeS002G035082P02AtanReduced_exact q11EdgeS002G035082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P02AtanMagnitude = N3.frac (9506352968291126040301) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (1 : Int) * 1016987362650000000000 < (9506352968291126040301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8489365605641126040300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P02AtanShifted.lo = N3.frac (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6b08a98becf8364
  have hBridge24 : q11EdgeS002G035082P02AtanShifted.hi = N3.frac (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8353bf6c4fb10ea0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (18887483225039977225928398609624765039950802197645375808988447746503483866124034649036832899506802855827083744427151724826168329424675764304297726104607 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P02AtanShifted.hi) = N3.frac (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (18887483224872239132774649799587516203207578198479937167491516026901012872950841594635233488581492774720102092576539481412254903338626255977092989529057 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P02AtanShifted.lo) = N3.frac (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P02AtanPositive.lo = N3.frac (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d7181e6dba1d9f27
  have hBridge46 : q11EdgeS002G035082P02AtanPositive.hi = N3.frac (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6fc2c7e1e3486a61
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P02AtanShifted.hi) = q11EdgeS002G035082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P02AtanShifted.lo) = q11EdgeS002G035082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P02AtanValue_exact : atanI q11EdgeS002G035082P02AtanArgument = q11EdgeS002G035082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P02AtanArgument q11EdgeS002G035082P02AtanMagnitude q11EdgeS002G035082P02AtanPositive q11EdgeS002G035082P02AtanValue
    q11EdgeS002G035082P02AtanMagnitude_exact q11EdgeS002G035082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P02AtanArgument = N3.frac (9506352968291126040301) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (0 : Int) * 1016987362650000000000 ≤ (9506352968291126040301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9506352968291126040301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P02AtanPositive.lo = N3.frac (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d7181e6dba1d9f27
  have hBridge10 : q11EdgeS002G035082P02AtanPositive.hi = N3.frac (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6fc2c7e1e3486a61
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1609929007614 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 459540890655192883307759633591091622902821835945623900542653006540482318921763307768124130002479024368628871207562622094450747129871762389263909742414229099696357376 rfl
  have hInt13 : (4949462958055544547112108621126096525010128679433197078929484686980689327653367237358996833851915449793949369848121604301537919606520366626745508534796339214647027101 : Int) * 1099511627776 < ((1609929007614 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2920727461483842454735126116794321267540582090408790173747027888803865517019014152768394822220958375652871227647335486759526514035357584043953421457585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P02AtanPositive.lo) = N3.frac (1609929007614) 1099511627776 := root129_rdn_cert (1609929007614 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1609929007616 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 596995332435085580837678187952534342950700421203344349871641815472472248223580871121900159763127253024608598130802362119052137322085974722282860488171266622128914431 rfl
  have hInt17 : (4949462958058743897355483748478627655159953551284440523720312007050435774573071429769098688749036292684152214011296672531311432408649500197886212722693981002965457507 : Int) * 1099511627776 ≤ (1609929007616 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2783273019703949757205207562432878547492703505151069724418039079871875587717196589414618792460310146996891500724095746734925123843143371710934470711828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS002G035082P02AtanPositive.hi) = N3.frac (1609929007616) 1099511627776 := root129_rup_cert (1609929007616 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P02AtanValue.lo = N3.frac (804964503807) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G035082P02AtanValue.hi = N3.frac (3144392593) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609929007614 : Int) * 549755813888 = (804964503807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P02AtanPositive.lo) = q11EdgeS002G035082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609929007616 : Int) * 2147483648 = (3144392593 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P02AtanPositive.hi) = q11EdgeS002G035082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P02 : EV := ⟨⟨((-210525622707 : Rat) / 549755813888), ((-421051245411 : Rat) / 1099511627776)⟩, ⟨((704076912485 : Rat) / 1099511627776), ((352038456243 : Rat) / 549755813888)⟩, ⟨((804964503807 : Rat) / 549755813888), ((3144392593 : Rat) / 2147483648)⟩⟩
theorem q11EdgeS002G035082P02AtU_exact : edge q11EdgeS002G035082P02U q11EdgeS002G035082Y = q11EdgeS002G035082P02 := by
  refine q11Edge082_exact q11EdgeS002G035082P02U q11EdgeS002G035082Y q11EdgeS002G035082P02LogArgument q11EdgeS002G035082P02AtanArgument q11EdgeS002G035082P02LogValue q11EdgeS002G035082P02AtanValue q11EdgeS002G035082P02
    q11EdgeS002G035082P02LogArgument_exact q11EdgeS002G035082P02AtanArgument_exact q11EdgeS002G035082P02LogValue_exact q11EdgeS002G035082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P02U = N3.frac (9506352968291126040301) (5039444834987502245000) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (5039444834987502245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039444834987502244999 rfl
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (9506352968291126040301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9506352968291126040301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P02LogValue.lo = N3.frac (704076912485) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G035082P02LogValue.hi = N3.frac (352038456243) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (704076912485 : Int) * (1099511627776 : Int) = (704076912485 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.lo) = N3.frac (704076912485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (352038456243 : Int) * (549755813888 : Int) = (352038456243 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.hi) = N3.frac (352038456243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P02AtanValue.lo = N3.frac (804964503807) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G035082P02AtanValue.hi = N3.frac (3144392593) (2147483648) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((704076912485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-395434715291 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.lo) - (1 : Rat)) = N3.frac (-395434715291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9506352968291126040301 : Int) * (-395434715291 : Int) * (5540928193604464310016404357120000 : Int) = (-3759141979471954176548222126942591 : Int) * 5039444834987502245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3759141979471954176548222126942591) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (804964503807 : Int) * (4328850151253487742200315904 : Int) = (1279123012114916897825859375 : Int) * 1007888966997500449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P02AtanValue.lo) = N3.frac (1279123012114916897825859375) (4328850151253487742200315904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3759141979471954176548222126942591 : Int) * 4328850151253487742200315904 + (1279123012114916897825859375 : Int) * 5540928193604464310016404357120000) * (5540928193604464310016404357120000 : Int) = (-2121864523964860547331122126942591 : Int) * 5540928193604464310016404357120000 * 4328850151253487742200315904 := rfl
  have hBridge57 : ((q11EdgeS002G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P02AtanValue.lo)) = N3.frac (-2121864523964860547331122126942591) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((352038456243 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-197717357645 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.hi) - (1 : Rat)) = N3.frac (-197717357645) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (554092819360446431001640435712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9506352968291126040301 : Int) * (-197717357645 : Int) * (554092819360446431001640435712000 : Int) = (-375914197946244782357993100090229 : Int) * 5039444834987502245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.hi) - (1 : Rat))) = N3.frac (-375914197946244782357993100090229) (554092819360446431001640435712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16909570903333936492969984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (3144392593 : Int) * (16909570903333936492969984 : Int) = (4996574266080101330390625 : Int) * 1007888966997500449 * 2147483648 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P02AtanValue.hi) = N3.frac (4996574266080101330390625) (16909570903333936492969984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (554092819360446431001640435712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16909570903333936492969984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (554092819360446431001640435712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-375914197946244782357993100090229 : Int) * 16909570903333936492969984 + (4996574266080101330390625 : Int) * 554092819360446431001640435712000) * (554092819360446431001640435712000 : Int) = (-212186452395332021963753100090229 : Int) * 554092819360446431001640435712000 * 16909570903333936492969984 := rfl
  have hBridge77 : ((q11EdgeS002G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P02AtanValue.hi)) = N3.frac (-212186452395332021963753100090229) (554092819360446431001640435712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5540928193604464310016404357120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-421051245414 : Int) * 5540928193604464310016404357120000 ≤ (-2121864523964860547331122126942591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1953825621836867076292481734672384 rfl
  have hInt80 : (-2121864523964860547331122126942591 : Int) * 1099511627776 < ((-421051245414 : Int)+1) * 5540928193604464310016404357120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3587102571767597233723922622447615 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P02AtanValue.lo))) = N3.frac (-421051245414) 1099511627776 := root129_rdn_cert (-421051245414 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (554092819360446431001640435712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-421051245411 : Int)-1) * 554092819360446431001640435712000 < (-212186452395332021963753100090229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356069372207676921181980690743295 rfl
  have hInt84 : (-212186452395332021963753100090229 : Int) * 1099511627776 ≤ (-421051245411 : Int) * 554092819360446431001640435712000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198023447152769509819659744968704 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P02AtanValue.hi))) = N3.frac (-421051245411) 1099511627776 := root129_rup_cert (-421051245411 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P02.g.lo = N3.frac (-210525622707) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-421051245414 : Int) * 549755813888 = (-210525622707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P02AtanValue.lo))) = q11EdgeS002G035082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P02.g.hi = N3.frac (-421051245411) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-421051245411 : Int) * 1099511627776 = (-421051245411 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P02AtanValue.hi))) = q11EdgeS002G035082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P02.l.lo = N3.frac (704076912485) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (704076912485 : Int) * 1099511627776 = (704076912485 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.lo) = q11EdgeS002G035082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P02.l.hi = N3.frac (352038456243) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (352038456243 : Int) * 549755813888 = (352038456243 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P02LogValue.hi) = q11EdgeS002G035082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P02.a.lo = N3.frac (804964503807) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (804964503807 : Int) * 549755813888 = (804964503807 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G035082P02AtanValue.lo = q11EdgeS002G035082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P02.a.hi = N3.frac (3144392593) (2147483648) := rfl
  have hInt112 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (3144392593 : Int) * 2147483648 = (3144392593 : Int) * 2147483648 := rfl
  have hBridge115 : q11EdgeS002G035082P02AtanValue.hi = q11EdgeS002G035082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P02_exact : edge (q11EdgeS002G035082X - pinnedEdge 2) q11EdgeS002G035082Y = q11EdgeS002G035082P02 := by
  rw [q11EdgeS002G035082P02U_exact]
  exact q11EdgeS002G035082P02AtU_exact

end Li2Lean.P0.Q11Data
end
