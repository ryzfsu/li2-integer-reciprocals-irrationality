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
def q11EdgeS002G035082F01U : Rat := ((19585242638266130530301 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082F01LogArgument : Rat := ((384615992495547463677742717807234291479150601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082F01AtanArgument : Rat := ((19585242638266130530301 : Rat) / 1016987362650000000000)
theorem q11EdgeS002G035082F01U_exact : q11EdgeS002G035082X + frequencyEdge 1 = q11EdgeS002G035082F01U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 2 + (3 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (19585242638266130530301 : Int) * 5039444834987502245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G035082X + frequencyEdge 1) = N3.frac (19585242638266130530301) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082F01U = N3.frac (19585242638266130530301) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19585242638266130530301 : Int) * 5039444834987502245000 = (19585242638266130530301 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X + frequencyEdge 1) = q11EdgeS002G035082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082F01LogArgument_exact : q11EdgeS002G035082F01U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082F01LogArgument := by
  have hBridge1 : q11EdgeS002G035082F01U = N3.frac (19585242638266130530301) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19585242638266130530301 : Int) * (19585242638266130530301 : Int) * (25396004244882213731232465343880040025000000 : Int) = (383581729199757661062720217807234291479150601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082F01U * q11EdgeS002G035082F01U) = N3.frac (383581729199757661062720217807234291479150601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01U ^ 2) = (q11EdgeS002G035082F01U * q11EdgeS002G035082F01U) := pow_two q11EdgeS002G035082F01U
  have hBridge8 : (q11EdgeS002G035082F01U ^ 2) = N3.frac (383581729199757661062720217807234291479150601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((383581729199757661062720217807234291479150601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (384615992495547463677742717807234291479150601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082F01U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (384615992495547463677742717807234291479150601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082F01LogArgument = N3.frac (384615992495547463677742717807234291479150601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384615992495547463677742717807234291479150601 : Int) * 25396004244882213731232465343880040025000000 = (384615992495547463677742717807234291479150601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082F01U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082F01AtanArgument_exact : q11EdgeS002G035082F01U / q11EdgeS002G035082Y = q11EdgeS002G035082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G035082F01U = N3.frac (19585242638266130530301) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19585242638266130530301 : Int) * 1007888966997500449 * (1016987362650000000000 : Int) = (19585242638266130530301 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082F01U / q11EdgeS002G035082Y) = N3.frac (19585242638266130530301) (1016987362650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082F01AtanArgument = N3.frac (19585242638266130530301) (1016987362650000000000) := rfl
  have hInt10 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19585242638266130530301 : Int) * 1016987362650000000000 = (19585242638266130530301 : Int) * 1016987362650000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082F01U / q11EdgeS002G035082Y) = q11EdgeS002G035082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082F01LogK : Int := 4
def q11EdgeS002G035082F01LogDown : Rat := ((1040738908913 : Rat) / 1099511627776)
def q11EdgeS002G035082F01LogUp : Rat := ((520369454457 : Rat) / 549755813888)
def q11EdgeS002G035082F01LogY : Rat := ((-58772718863 : Rat) / 2140250536689)
theorem q11EdgeS002G035082F01LogK_exact : logRed q11EdgeS002G035082F01LogArgument = q11EdgeS002G035082F01LogK := by
  have hBridge1 : q11EdgeS002G035082F01LogArgument = N3.frac (384615992495547463677742717807234291479150601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4773843124458914170685538049260671189790599 : Int) * 384615992495547463677742717807234291479150601 + (72298633817633714749620860694605840831141583 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082F01LogArgument.num = (384615992495547463677742717807234291479150601 : Int) ∧ q11EdgeS002G035082F01LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (-4773843124458914170685538049260671189790599) (72298633817633714749620860694605840831141583) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384615992495547463677742717807234291479150601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384615992495547463677742717807234291479150601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384615992495547463677742717807234291479150601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406336067918115419699719445502080640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384615992495547463677742717807234291479150601 : Int) * 1 * (406336067918115419699719445502080640400000000 : Int) = (384615992495547463677742717807234291479150601 : Int) * 25396004244882213731232465343880040025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082F01LogArgument / pow2z (4 : Int)) = N3.frac (384615992495547463677742717807234291479150601) (406336067918115419699719445502080640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (406336067918115419699719445502080640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406336067918115419699719445502080640399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384615992495547463677742717807234291479150601 : Int) * 3 ≤ (4 : Int) * 406336067918115419699719445502080640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471496294185819287765649628586619687162548197 rfl
  have hBridge42 : (q11EdgeS002G035082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (406336067918115419699719445502080640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406336067918115419699719445502080640399999999 rfl
  have hInt45 : (2 : Int) * 406336067918115419699719445502080640400000000 ≤ (384615992495547463677742717807234291479150601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341175841650411551633789262417541593637451803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G035082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384615992495547463677742717807234291479150601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G035082F01LogDown_exact : rdn (q11EdgeS002G035082F01LogArgument / pow2z q11EdgeS002G035082F01LogK) = q11EdgeS002G035082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogArgument = N3.frac (384615992495547463677742717807234291479150601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406336067918115419699719445502080640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384615992495547463677742717807234291479150601 : Int) * 1 * (406336067918115419699719445502080640400000000 : Int) = (384615992495547463677742717807234291479150601 : Int) * 25396004244882213731232465343880040025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F01LogArgument / pow2z q11EdgeS002G035082F01LogK) = N3.frac (384615992495547463677742717807234291479150601) (406336067918115419699719445502080640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406336067918115419699719445502080640400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1040738908913 : Int) * 406336067918115419699719445502080640400000000 ≤ (384615992495547463677742717807234291479150601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363086895096049353517626051610616186158693376 rfl
  have hInt18 : (384615992495547463677742717807234291479150601 : Int) * 1099511627776 < ((1040738908913 : Int)+1) * 406336067918115419699719445502080640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43249172822066066182093393891464454241306623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082F01LogArgument / pow2z q11EdgeS002G035082F01LogK)) = N3.frac (1040738908913) 1099511627776 := root129_rdn_cert (1040738908913 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F01LogDown = N3.frac (1040738908913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040738908913 : Int) * 1099511627776 = (1040738908913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082F01LogArgument / pow2z q11EdgeS002G035082F01LogK)) = q11EdgeS002G035082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F01LogUp_exact : rup (q11EdgeS002G035082F01LogArgument / pow2z q11EdgeS002G035082F01LogK) = q11EdgeS002G035082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogArgument = N3.frac (384615992495547463677742717807234291479150601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (406336067918115419699719445502080640400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384615992495547463677742717807234291479150601 : Int) * 1 * (406336067918115419699719445502080640400000000 : Int) = (384615992495547463677742717807234291479150601 : Int) * 25396004244882213731232465343880040025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F01LogArgument / pow2z q11EdgeS002G035082F01LogK) = N3.frac (384615992495547463677742717807234291479150601) (406336067918115419699719445502080640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (406336067918115419699719445502080640400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1040738908914 : Int)-1) * 406336067918115419699719445502080640400000000 < (384615992495547463677742717807234291479150601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363086895096049353517626051610616186158693375 rfl
  have hInt18 : (384615992495547463677742717807234291479150601 : Int) * 1099511627776 ≤ (1040738908914 : Int) * 406336067918115419699719445502080640400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43249172822066066182093393891464454241306624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082F01LogArgument / pow2z q11EdgeS002G035082F01LogK)) = N3.frac (1040738908914) 1099511627776 := root129_rup_cert (1040738908914 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F01LogUp = N3.frac (520369454457) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040738908914 : Int) * 549755813888 = (520369454457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082F01LogArgument / pow2z q11EdgeS002G035082F01LogK)) = q11EdgeS002G035082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F01LogY_exact : logCoordinate q11EdgeS002G035082F01LogDown = q11EdgeS002G035082F01LogY := by
  have hBridge1 : q11EdgeS002G035082F01LogDown = N3.frac (1040738908913) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1040738908913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-58772718863 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082F01LogDown - (1 : Rat)) = N3.frac (-58772718863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1040738908913 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2140250536689 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082F01LogDown + (1 : Rat)) = N3.frac (2140250536689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58772718863 : Int) * 1099511627776 * (2140250536689 : Int) = (-58772718863 : Int) * 1099511627776 * (2140250536689 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082F01LogDown - (1 : Rat)) / (q11EdgeS002G035082F01LogDown + (1 : Rat))) = N3.frac (-58772718863) (2140250536689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082F01LogDown = ((q11EdgeS002G035082F01LogDown - (1 : Rat)) / (q11EdgeS002G035082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082F01LogDown = N3.frac (-58772718863) (2140250536689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt23 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58772718863 : Int) * 2140250536689 = (-58772718863 : Int) * 2140250536689 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082F01LogDown = q11EdgeS002G035082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082F01LogH0 : Rat := ((258877807759225108701256667400819432960722398102873134339108510710522819348350953038677514466951113336990481111663586020058244 : Rat) / 258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795)
def q11EdgeS002G035082F01LogH1 : Rat := ((18842203778785565384529237880174611047498571128449975525289437735272725931839738976250709255813797721 : Rat) / 56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395)
def q11EdgeS002G035082F01LogH2 : Rat := ((2468261439598962520959792827479669432226309052245507632870920154972788744224 : Rat) / 12334659423738736305983424686780334149839241651068413357936039016637662057995)
def q11EdgeS002G035082F01LogH3 : Rat := ((76981202506326007011024505538922962639257759961725 : Rat) / 538552354540540817046921268164286858061892694271919)
def q11EdgeS002G035082F01LogH4 : Rat := ((1867351261115408185556476 : Rat) / 16795798652591025961969977)
def q11EdgeS002G035082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F01LogP1 : Rat := ((3454232482549236012769 : Rat) / 4580672359797552535082721)
def q11EdgeS002G035082F01LogP2 : Rat := ((11931722043498258075483353323038389131047361 : Rat) / 20982559267813278586243685772634552911502312763841)
def q11EdgeS002G035082F01LogP3 : Rat := ((41214941855400431395392374944497275080998800321237121180539752609 : Rat) / 96114229275886256929740971585301305063682402475857766425475628701072691361)
def q11EdgeS002G035082F01LogP4 : Rat := ((142365990923302247573943230557893269678056378115322461008499272544843777456268825064321 : Rat) / 440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281)
def q11EdgeS002G035082F01LogP5 : Rat := ((491765230257580323482142575165258597061504202771856920129385804646786788777990138141234796216846036002314849 : Rat) / 2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601)
def q11EdgeS002G035082F01LogP6 : Rat := ((1698671432144038354381186841798043973856542082094921957159354861698661817658516550099209034099175601612520140929399650118922306881 : Rat) / 9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321)
theorem q11EdgeS002G035082F01LogH6_exact : hsum (q11EdgeS002G035082F01LogY ^ 2) 6 0 = q11EdgeS002G035082F01LogH6 := by
  have hBridge1 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt2 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge6 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge8 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082F01LogH5_exact : hsum (q11EdgeS002G035082F01LogY ^ 2) 5 1 = q11EdgeS002G035082F01LogH5 := by
  have hBridge1 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt2 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge6 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge8 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3454232482549236012769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4580672359797552535082721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH6)) = q11EdgeS002G035082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 5 0 q11EdgeS002G035082F01LogH6 q11EdgeS002G035082F01LogH5 q11EdgeS002G035082F01LogH6_exact hBridge32
theorem q11EdgeS002G035082F01LogH4_exact : hsum (q11EdgeS002G035082F01LogY ^ 2) 4 2 = q11EdgeS002G035082F01LogH4 := by
  have hBridge1 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt2 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge6 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge8 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogH4 = N3.frac (1867351261115408185556476) (16795798652591025961969977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50387395957773077885909931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3454232482549236012769 : Int) * (1 : Int) * (50387395957773077885909931 : Int) = (3454232482549236012769 : Int) * 4580672359797552535082721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH5) = N3.frac (3454232482549236012769) (50387395957773077885909931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50387395957773077885909931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16795798652591025961969977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50387395957773077885909931 + (3454232482549236012769 : Int) * 9) * (16795798652591025961969977 : Int) = (1867351261115408185556476 : Int) * 9 * 50387395957773077885909931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH5)) = N3.frac (1867351261115408185556476) (16795798652591025961969977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16795798652591025961969977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16795798652591025961969977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1867351261115408185556476 : Int) * 16795798652591025961969977 = (1867351261115408185556476 : Int) * 16795798652591025961969977 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH5)) = q11EdgeS002G035082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 4 1 q11EdgeS002G035082F01LogH5 q11EdgeS002G035082F01LogH4 q11EdgeS002G035082F01LogH5_exact hBridge32
theorem q11EdgeS002G035082F01LogH3_exact : hsum (q11EdgeS002G035082F01LogY ^ 2) 3 3 = q11EdgeS002G035082F01LogH3 := by
  have hBridge1 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt2 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge6 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge8 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogH3 = N3.frac (76981202506326007011024505538922962639257759961725) (538552354540540817046921268164286858061892694271919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F01LogH4 = N3.frac (1867351261115408185556476) (16795798652591025961969977) := rfl
  have hInt19 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16795798652591025961969977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76936050648648688149560181166326694008841813467417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3454232482549236012769 : Int) * (1867351261115408185556476 : Int) * (76936050648648688149560181166326694008841813467417 : Int) = (6450265382474123066332053228038375773706642044 : Int) * 4580672359797552535082721 * 16795798652591025961969977 := rfl
  have hBridge23 : ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH4) = N3.frac (6450265382474123066332053228038375773706642044) (76936050648648688149560181166326694008841813467417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76936050648648688149560181166326694008841813467417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (538552354540540817046921268164286858061892694271919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76936050648648688149560181166326694008841813467417 + (6450265382474123066332053228038375773706642044 : Int) * 7) * (538552354540540817046921268164286858061892694271919 : Int) = (76981202506326007011024505538922962639257759961725 : Int) * 7 * 76936050648648688149560181166326694008841813467417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH4)) = N3.frac (76981202506326007011024505538922962639257759961725) (538552354540540817046921268164286858061892694271919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (538552354540540817046921268164286858061892694271919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (538552354540540817046921268164286858061892694271919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76981202506326007011024505538922962639257759961725 : Int) * 538552354540540817046921268164286858061892694271919 = (76981202506326007011024505538922962639257759961725 : Int) * 538552354540540817046921268164286858061892694271919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH4)) = q11EdgeS002G035082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 3 2 q11EdgeS002G035082F01LogH4 q11EdgeS002G035082F01LogH3 q11EdgeS002G035082F01LogH4_exact hBridge32
theorem q11EdgeS002G035082F01LogH2_exact : hsum (q11EdgeS002G035082F01LogY ^ 2) 2 4 = q11EdgeS002G035082F01LogH2 := by
  have hBridge1 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt2 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge6 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge8 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogH2 = N3.frac (2468261439598962520959792827479669432226309052245507632870920154972788744224) (12334659423738736305983424686780334149839241651068413357936039016637662057995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F01LogH3 = N3.frac (76981202506326007011024505538922962639257759961725) (538552354540540817046921268164286858061892694271919) := rfl
  have hInt19 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (538552354540540817046921268164286858061892694271919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2466931884747747261196684937356066829967848330213682671587207803327532411599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3454232482549236012769 : Int) * (76981202506326007011024505538922962639257759961725 : Int) * (2466931884747747261196684937356066829967848330213682671587207803327532411599 : Int) = (265910970243051952621578024720520451692144406364992256742470329051266525 : Int) * 4580672359797552535082721 * 538552354540540817046921268164286858061892694271919 := rfl
  have hBridge23 : ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH3) = N3.frac (265910970243051952621578024720520451692144406364992256742470329051266525) (2466931884747747261196684937356066829967848330213682671587207803327532411599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2466931884747747261196684937356066829967848330213682671587207803327532411599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12334659423738736305983424686780334149839241651068413357936039016637662057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2466931884747747261196684937356066829967848330213682671587207803327532411599 + (265910970243051952621578024720520451692144406364992256742470329051266525 : Int) * 5) * (12334659423738736305983424686780334149839241651068413357936039016637662057995 : Int) = (2468261439598962520959792827479669432226309052245507632870920154972788744224 : Int) * 5 * 2466931884747747261196684937356066829967848330213682671587207803327532411599 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH3)) = N3.frac (2468261439598962520959792827479669432226309052245507632870920154972788744224) (12334659423738736305983424686780334149839241651068413357936039016637662057995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12334659423738736305983424686780334149839241651068413357936039016637662057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12334659423738736305983424686780334149839241651068413357936039016637662057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2468261439598962520959792827479669432226309052245507632870920154972788744224 : Int) * 12334659423738736305983424686780334149839241651068413357936039016637662057995 = (2468261439598962520959792827479669432226309052245507632870920154972788744224 : Int) * 12334659423738736305983424686780334149839241651068413357936039016637662057995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH3)) = q11EdgeS002G035082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 2 3 q11EdgeS002G035082F01LogH3 q11EdgeS002G035082F01LogH2 q11EdgeS002G035082F01LogH3_exact hBridge32
theorem q11EdgeS002G035082F01LogH1_exact : hsum (q11EdgeS002G035082F01LogY ^ 2) 1 5 = q11EdgeS002G035082F01LogH1 := by
  have hBridge1 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt2 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge6 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge8 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogH1 = N3.frac (18842203778785565384529237880174611047498571128449975525289437735272725931839738976250709255813797721) (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F01LogH2 = N3.frac (2468261439598962520959792827479669432226309052245507632870920154972788744224) (12334659423738736305983424686780334149839241651068413357936039016637662057995) := rfl
  have hInt19 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12334659423738736305983424686780334149839241651068413357936039016637662057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3454232482549236012769 : Int) * (2468261439598962520959792827479669432226309052245507632870920154972788744224 : Int) * (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 : Int) = (8525948840086475464956728302071921550947832637603215562758517230905860372787944741538152338996256 : Int) * 4580672359797552535082721 * 12334659423738736305983424686780334149839241651068413357936039016637662057995 := rfl
  have hBridge23 : ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH2) = N3.frac (8525948840086475464956728302071921550947832637603215562758517230905860372787944741538152338996256) (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 + (8525948840086475464956728302071921550947832637603215562758517230905860372787944741538152338996256 : Int) * 3) * (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 : Int) = (18842203778785565384529237880174611047498571128449975525289437735272725931839738976250709255813797721 : Int) * 3 * 56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH2)) = N3.frac (18842203778785565384529237880174611047498571128449975525289437735272725931839738976250709255813797721) (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18842203778785565384529237880174611047498571128449975525289437735272725931839738976250709255813797721 : Int) * 56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 = (18842203778785565384529237880174611047498571128449975525289437735272725931839738976250709255813797721 : Int) * 56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH2)) = q11EdgeS002G035082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 1 4 q11EdgeS002G035082F01LogH2 q11EdgeS002G035082F01LogH1 q11EdgeS002G035082F01LogH2_exact hBridge32
theorem q11EdgeS002G035082F01LogH0_exact : hsum (q11EdgeS002G035082F01LogY ^ 2) 0 6 = q11EdgeS002G035082F01LogH0 := by
  have hBridge1 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt2 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge6 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge8 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F01LogH0 = N3.frac (258877807759225108701256667400819432960722398102873134339108510710522819348350953038677514466951113336990481111663586020058244) (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F01LogH1 = N3.frac (18842203778785565384529237880174611047498571128449975525289437735272725931839738976250709255813797721) (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395) := rfl
  have hInt19 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3454232482549236012769 : Int) * (18842203778785565384529237880174611047498571128449975525289437735272725931839738976250709255813797721 : Int) * (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 : Int) = (65085352335493059339216882605254150203395030405712833449374393773481174148835625731763994786991728968227227014577539099449 : Int) * 4580672359797552535082721 * 56501033489836436727192843455617617377842869887437116929180037654125460214400853094527513310424404395 := rfl
  have hBridge23 : ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH1) = N3.frac (65085352335493059339216882605254150203395030405712833449374393773481174148835625731763994786991728968227227014577539099449) (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 + (65085352335493059339216882605254150203395030405712833449374393773481174148835625731763994786991728968227227014577539099449 : Int) * 1) * (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 : Int) = (258877807759225108701256667400819432960722398102873134339108510710522819348350953038677514466951113336990481111663586020058244 : Int) * 1 * 258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH1)) = N3.frac (258877807759225108701256667400819432960722398102873134339108510710522819348350953038677514466951113336990481111663586020058244) (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258877807759225108701256667400819432960722398102873134339108510710522819348350953038677514466951113336990481111663586020058244 : Int) * 258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 = (258877807759225108701256667400819432960722398102873134339108510710522819348350953038677514466951113336990481111663586020058244 : Int) * 258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F01LogY ^ 2) * q11EdgeS002G035082F01LogH1)) = q11EdgeS002G035082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 0 5 q11EdgeS002G035082F01LogH1 q11EdgeS002G035082F01LogH0 q11EdgeS002G035082F01LogH1_exact hBridge32
theorem q11EdgeS002G035082F01LogP0_exact : (q11EdgeS002G035082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F01LogP0 := by
  have hBridge1 : q11EdgeS002G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082F01LogP1_exact : (q11EdgeS002G035082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F01LogP1 := by
  have hBridge1 : q11EdgeS002G035082F01LogP1 = N3.frac (3454232482549236012769) (4580672359797552535082721) := rfl
  have hBridge2 : q11EdgeS002G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt4 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge8 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge10 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3454232482549236012769 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 1 * 4580672359797552535082721 := rfl
  have hBridge15 : (q11EdgeS002G035082F01LogP0 * (q11EdgeS002G035082F01LogY ^ 2)) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3454232482549236012769 : Int) * 4580672359797552535082721 = (3454232482549236012769 : Int) * 4580672359797552535082721 := rfl
  have hBridge19 : (q11EdgeS002G035082F01LogP0 * (q11EdgeS002G035082F01LogY ^ 2)) = q11EdgeS002G035082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 0 q11EdgeS002G035082F01LogP0 q11EdgeS002G035082F01LogP1 q11EdgeS002G035082F01LogP0_exact hBridge19
theorem q11EdgeS002G035082F01LogP2_exact : (q11EdgeS002G035082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F01LogP2 := by
  have hBridge1 : q11EdgeS002G035082F01LogP2 = N3.frac (11931722043498258075483353323038389131047361) (20982559267813278586243685772634552911502312763841) := rfl
  have hBridge2 : q11EdgeS002G035082F01LogP1 = N3.frac (3454232482549236012769) (4580672359797552535082721) := rfl
  have hBridge3 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt4 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge8 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge10 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge9.trans hBridge8
  have hInt11 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20982559267813278586243685772634552911502312763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3454232482549236012769 : Int) * (3454232482549236012769 : Int) * (20982559267813278586243685772634552911502312763841 : Int) = (11931722043498258075483353323038389131047361 : Int) * 4580672359797552535082721 * 4580672359797552535082721 := rfl
  have hBridge15 : (q11EdgeS002G035082F01LogP1 * (q11EdgeS002G035082F01LogY ^ 2)) = N3.frac (11931722043498258075483353323038389131047361) (20982559267813278586243685772634552911502312763841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20982559267813278586243685772634552911502312763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20982559267813278586243685772634552911502312763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11931722043498258075483353323038389131047361 : Int) * 20982559267813278586243685772634552911502312763841 = (11931722043498258075483353323038389131047361 : Int) * 20982559267813278586243685772634552911502312763841 := rfl
  have hBridge19 : (q11EdgeS002G035082F01LogP1 * (q11EdgeS002G035082F01LogY ^ 2)) = q11EdgeS002G035082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 1 q11EdgeS002G035082F01LogP1 q11EdgeS002G035082F01LogP2 q11EdgeS002G035082F01LogP1_exact hBridge19
theorem q11EdgeS002G035082F01LogP3_exact : (q11EdgeS002G035082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F01LogP3 := by
  have hBridge1 : q11EdgeS002G035082F01LogP3 = N3.frac (41214941855400431395392374944497275080998800321237121180539752609) (96114229275886256929740971585301305063682402475857766425475628701072691361) := rfl
  have hBridge2 : q11EdgeS002G035082F01LogP2 = N3.frac (11931722043498258075483353323038389131047361) (20982559267813278586243685772634552911502312763841) := rfl
  have hBridge3 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt4 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge8 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge10 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge9.trans hBridge8
  have hInt11 : (20982559267813278586243685772634552911502312763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96114229275886256929740971585301305063682402475857766425475628701072691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11931722043498258075483353323038389131047361 : Int) * (3454232482549236012769 : Int) * (96114229275886256929740971585301305063682402475857766425475628701072691361 : Int) = (41214941855400431395392374944497275080998800321237121180539752609 : Int) * 20982559267813278586243685772634552911502312763841 * 4580672359797552535082721 := rfl
  have hBridge15 : (q11EdgeS002G035082F01LogP2 * (q11EdgeS002G035082F01LogY ^ 2)) = N3.frac (41214941855400431395392374944497275080998800321237121180539752609) (96114229275886256929740971585301305063682402475857766425475628701072691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96114229275886256929740971585301305063682402475857766425475628701072691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96114229275886256929740971585301305063682402475857766425475628701072691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41214941855400431395392374944497275080998800321237121180539752609 : Int) * 96114229275886256929740971585301305063682402475857766425475628701072691361 = (41214941855400431395392374944497275080998800321237121180539752609 : Int) * 96114229275886256929740971585301305063682402475857766425475628701072691361 := rfl
  have hBridge19 : (q11EdgeS002G035082F01LogP2 * (q11EdgeS002G035082F01LogY ^ 2)) = q11EdgeS002G035082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 2 q11EdgeS002G035082F01LogP2 q11EdgeS002G035082F01LogP3 q11EdgeS002G035082F01LogP2_exact hBridge19
theorem q11EdgeS002G035082F01LogP4_exact : (q11EdgeS002G035082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F01LogP4 := by
  have hBridge1 : q11EdgeS002G035082F01LogP4 = N3.frac (142365990923302247573943230557893269678056378115322461008499272544843777456268825064321) (440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281) := rfl
  have hBridge2 : q11EdgeS002G035082F01LogP3 = N3.frac (41214941855400431395392374944497275080998800321237121180539752609) (96114229275886256929740971585301305063682402475857766425475628701072691361) := rfl
  have hBridge3 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt4 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge8 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge10 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge9.trans hBridge8
  have hInt11 : (96114229275886256929740971585301305063682402475857766425475628701072691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41214941855400431395392374944497275080998800321237121180539752609 : Int) * (3454232482549236012769 : Int) * (440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281 : Int) = (142365990923302247573943230557893269678056378115322461008499272544843777456268825064321 : Int) * 96114229275886256929740971585301305063682402475857766425475628701072691361 * 4580672359797552535082721 := rfl
  have hBridge15 : (q11EdgeS002G035082F01LogP3 * (q11EdgeS002G035082F01LogY ^ 2)) = N3.frac (142365990923302247573943230557893269678056378115322461008499272544843777456268825064321) (440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142365990923302247573943230557893269678056378115322461008499272544843777456268825064321 : Int) * 440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281 = (142365990923302247573943230557893269678056378115322461008499272544843777456268825064321 : Int) * 440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281 := rfl
  have hBridge19 : (q11EdgeS002G035082F01LogP3 * (q11EdgeS002G035082F01LogY ^ 2)) = q11EdgeS002G035082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 3 q11EdgeS002G035082F01LogP3 q11EdgeS002G035082F01LogP4 q11EdgeS002G035082F01LogP3_exact hBridge19
theorem q11EdgeS002G035082F01LogP5_exact : (q11EdgeS002G035082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F01LogP5 := by
  have hBridge1 : q11EdgeS002G035082F01LogP5 = N3.frac (491765230257580323482142575165258597061504202771856920129385804646786788777990138141234796216846036002314849) (2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601) := rfl
  have hBridge2 : q11EdgeS002G035082F01LogP4 = N3.frac (142365990923302247573943230557893269678056378115322461008499272544843777456268825064321) (440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281) := rfl
  have hBridge3 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt4 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge8 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge10 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge9.trans hBridge8
  have hInt11 : (440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142365990923302247573943230557893269678056378115322461008499272544843777456268825064321 : Int) * (3454232482549236012769 : Int) * (2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601 : Int) = (491765230257580323482142575165258597061504202771856920129385804646786788777990138141234796216846036002314849 : Int) * 440267793427296909562541637316500914632541843278730781266337955746432157514811842295019584237073281 * 4580672359797552535082721 := rfl
  have hBridge15 : (q11EdgeS002G035082F01LogP4 * (q11EdgeS002G035082F01LogY ^ 2)) = N3.frac (491765230257580323482142575165258597061504202771856920129385804646786788777990138141234796216846036002314849) (2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491765230257580323482142575165258597061504202771856920129385804646786788777990138141234796216846036002314849 : Int) * 2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601 = (491765230257580323482142575165258597061504202771856920129385804646786788777990138141234796216846036002314849 : Int) * 2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601 := rfl
  have hBridge19 : (q11EdgeS002G035082F01LogP4 * (q11EdgeS002G035082F01LogY ^ 2)) = q11EdgeS002G035082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 4 q11EdgeS002G035082F01LogP4 q11EdgeS002G035082F01LogP5 q11EdgeS002G035082F01LogP4_exact hBridge19
theorem q11EdgeS002G035082F01LogP6_exact : (q11EdgeS002G035082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F01LogP6 := by
  have hBridge1 : q11EdgeS002G035082F01LogP6 = N3.frac (1698671432144038354381186841798043973856542082094921957159354861698661817658516550099209034099175601612520140929399650118922306881) (9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321) := rfl
  have hBridge2 : q11EdgeS002G035082F01LogP5 = N3.frac (491765230257580323482142575165258597061504202771856920129385804646786788777990138141234796216846036002314849) (2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601) := rfl
  have hBridge3 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hInt4 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge8 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge10 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge9.trans hBridge8
  have hInt11 : (2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491765230257580323482142575165258597061504202771856920129385804646786788777990138141234796216846036002314849 : Int) * (3454232482549236012769 : Int) * (9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321 : Int) = (1698671432144038354381186841798043973856542082094921957159354861698661817658516550099209034099175601612520140929399650118922306881 : Int) * 2016722512261477524482473640401668925796251971993252635109032231039605232526250265555421432250629519023550030269992273877601 * 4580672359797552535082721 := rfl
  have hBridge15 : (q11EdgeS002G035082F01LogP5 * (q11EdgeS002G035082F01LogY ^ 2)) = N3.frac (1698671432144038354381186841798043973856542082094921957159354861698661817658516550099209034099175601612520140929399650118922306881) (9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1698671432144038354381186841798043973856542082094921957159354861698661817658516550099209034099175601612520140929399650118922306881 : Int) * 9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321 = (1698671432144038354381186841798043973856542082094921957159354861698661817658516550099209034099175601612520140929399650118922306881 : Int) * 9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321 := rfl
  have hBridge19 : (q11EdgeS002G035082F01LogP5 * (q11EdgeS002G035082F01LogY ^ 2)) = q11EdgeS002G035082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01LogY ^ 2) 5 q11EdgeS002G035082F01LogP5 q11EdgeS002G035082F01LogP6 q11EdgeS002G035082F01LogP5_exact hBridge19
def q11EdgeS002G035082F01LogPositive : QI := ⟨((2988091696067 : Rat) / 1099511627776), ((2988091696069 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082F01LogPositive_exact : logPos q11EdgeS002G035082F01LogArgument q11EdgeS002G035082F01LogK = q11EdgeS002G035082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082F01LogArgument q11EdgeS002G035082F01LogK q11EdgeS002G035082F01LogDown q11EdgeS002G035082F01LogUp q11EdgeS002G035082F01LogY q11EdgeS002G035082F01LogH0 q11EdgeS002G035082F01LogP6 q11EdgeS002G035082F01LogPositive
    q11EdgeS002G035082F01LogDown_exact q11EdgeS002G035082F01LogUp_exact q11EdgeS002G035082F01LogY_exact q11EdgeS002G035082F01LogH0_exact q11EdgeS002G035082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F01LogDown = N3.frac (1040738908913) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082F01LogUp = N3.frac (520369454457) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082F01LogY = N3.frac (-58772718863) (2140250536689) := rfl
  have hBridge7 : q11EdgeS002G035082F01LogH0 = N3.frac (258877807759225108701256667400819432960722398102873134339108510710522819348350953038677514466951113336990481111663586020058244) (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795) := rfl
  have hBridge8 : q11EdgeS002G035082F01LogP6 = N3.frac (1698671432144038354381186841798043973856542082094921957159354861698661817658516550099209034099175601612520140929399650118922306881) (9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1040738908913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040738908912 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2140250536689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2140250536688 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58772718863 : Int) * 1 < (0 : Int) * 2140250536689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58772718862 rfl
  have hBridge16 : q11EdgeS002G035082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082F01LogY) = N3.frac (58772718863) (2140250536689) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58772718863) (2140250536689))
  have hInt18 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58772718863 : Int) * (258877807759225108701256667400819432960722398102873134339108510710522819348350953038677514466951113336990481111663586020058244 : Int) * (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 : Int) = (-15214952615302697308429573167952657469227613225087327277068055806040182037306767425600309123085733088919791324882915651391300253497456572 : Int) * 2140250536689 * 258812722406889615641917450518214178810519003072467421505659136316749338174202117412945750472164121608022253884649008480958795 := rfl
  have hBridge22 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0) = N3.frac (-15214952615302697308429573167952657469227613225087327277068055806040182037306767425600309123085733088919791324882915651391300253497456572) (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15214952615302697308429573167952657469227613225087327277068055806040182037306767425600309123085733088919791324882915651391300253497456572 : Int) * (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 : Int) = (-30429905230605394616859146335905314938455226450174654554136111612080364074613534851200618246171466177839582649765831302782600506994913144 : Int) * 1 * 553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) = N3.frac (-30429905230605394616859146335905314938455226450174654554136111612080364074613534851200618246171466177839582649765831302782600506994913144) (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19771516892467755678277046200507154266818384462198626291839197588429123175524886559782188548757521690958704308512984665825366543459713896587087865611200792325169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58772718863 : Int) * (1698671432144038354381186841798043973856542082094921957159354861698661817658516550099209034099175601612520140929399650118922306881 : Int) * (19771516892467755678277046200507154266818384462198626291839197588429123175524886559782188548757521690958704308512984665825366543459713896587087865611200792325169 : Int) = (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303 : Int) * 2140250536689 * 9237945069297630829109148069967333603139857645915928589120616293365114031395959427130531275084603292642470638251634291878990804446217988155964032321 := rfl
  have hBridge32 : ((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) = N3.frac (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303) (19771516892467755678277046200507154266818384462198626291839197588429123175524886559782188548757521690958704308512984665825366543459713896587087865611200792325169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2140250536689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58772718863 : Int) * (-58772718863 : Int) * (4580672359797552535082721 : Int) = (3454232482549236012769 : Int) * 2140250536689 * 2140250536689 := rfl
  have hBridge37 : (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) = N3.frac (3454232482549236012769) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082F01LogY ^ 2) = (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogY) := pow_two q11EdgeS002G035082F01LogY
  have hBridge39 : (q11EdgeS002G035082F01LogY ^ 2) = N3.frac (3454232482549236012769) (4580672359797552535082721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4580672359797552535082721 - (3454232482549236012769 : Int) * 1) * (4580672359797552535082721 : Int) = (4577218127315003299069952 : Int) * 1 * 4580672359797552535082721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2)) = N3.frac (4577218127315003299069952) (4580672359797552535082721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19771516892467755678277046200507154266818384462198626291839197588429123175524886559782188548757521690958704308512984665825366543459713896587087865611200792325169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4580672359797552535082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19756607418374251327064413687209167637623663729700941134798623477506102059406402301605023596729184980174468391850826848368995059661413821531675788800860228681728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4577218127315003299069952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303 : Int) * 4580672359797552535082721 * (19756607418374251327064413687209167637623663729700941134798623477506102059406402301605023596729184980174468391850826848368995059661413821531675788800860228681728 : Int) = (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303 : Int) * 19771516892467755678277046200507154266818384462198626291839197588429123175524886559782188548757521690958704308512984665825366543459713896587087865611200792325169 * (4577218127315003299069952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))) = N3.frac (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303) (19756607418374251327064413687209167637623663729700941134798623477506102059406402301605023596729184980174468391850826848368995059661413821531675788800860228681728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19756607418374251327064413687209167637623663729700941134798623477506102059406402301605023596729184980174468391850826848368995059661413821531675788800860228681728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303 : Int) * (9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864 : Int) = (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303 : Int) * 1 * 19756607418374251327064413687209167637623663729700941134798623477506102059406402301605023596729184980174468391850826848368995059661413821531675788800860228681728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2)))) = N3.frac (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303) (9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G035082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G035082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G035082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((520369454457 : Int) * 1099511627776 - (1040738908913 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G035082F01LogUp - q11EdgeS002G035082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1040738908913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1040738908913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1040738908913 : Int) = (1 : Int) * 1099511627776 * (1040738908913 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082F01LogUp - q11EdgeS002G035082F01LogDown) / q11EdgeS002G035082F01LogDown) = N3.frac (1) (1040738908913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30429905230605394616859146335905314938455226450174654554136111612080364074613534851200618246171466177839582649765831302782600506994913144 : Int) * 9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864 - (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303 : Int) * 553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755) * (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) = (-18993315522818815634717324605086329141093752038901665996547384739971677723648533330457502436127209427645498858355789843348205227475576064096360389775034394359117 : Int) * 553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 * 9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) = N3.frac (-18993315522818815634717324605086329141093752038901665996547384739971677723648533330457502436127209427645498858355789843348205227475576064096360389775034394359117) (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18993315522818815634717324605086329141093752038901665996547384739971677723648533330457502436127209427645498858355789843348205227475576064096360389775034394359117 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240) * (32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 : Int) = (89607549242066195924446424324092927295371576596279809723822400857367798860748455307192576199142802106212843724235842027855642928067209981293180083910257167000512155632016125507 : Int) * 345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) + ((q11EdgeS002G035082F01LogK : Rat) * L2.lo)) = N3.frac (89607549242066195924446424324092927295371576596279809723822400857367798860748455307192576199142802106212843724235842027855642928067209981293180083910257167000512155632016125507) (32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30429905230605394616859146335905314938455226450174654554136111612080364074613534851200618246171466177839582649765831302782600506994913144 : Int) * 9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864 + (99835538522011147523534658589271295898781869684293514268052493377067697632556562136613467319780628093641535703768745167809985258856423396303 : Int) * 553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755) * (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) = (-18993315522818815627728836908545548814446325937652675283632653862071131724884858794062763601848250078082556145971145876793297728211763902349661421655084756617907 : Int) * 553924068033286675708794752716642497369062707964481638836954946952618981727221637167417334684491136426859890564475455499763773636044729755 * 9878303709187125663532206843604583818811831864850470567399311738753051029703201150802511798364592490087234195925413424184497529830706910765837894400430114340864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) = N3.frac (-18993315522818815627728836908545548814446325937652675283632653862071131724884858794062763601848250078082556145971145876793297728211763902349661421655084756617907) (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1040738908913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18993315522818815627728836908545548814446325937652675283632653862071131724884858794062763601848250078082556145971145876793297728211763902349661421655084756617907 : Int) * 1040738908913 + (1 : Int) * 345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240) * (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) = (-18993315522486608743888337199585642219654382488361193864292228920447667466782831615510829204234500244179539291719359982260844110999321546894728366200939626613427 : Int) * 345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 * 1040738908913 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) + ((q11EdgeS002G035082F01LogUp - q11EdgeS002G035082F01LogDown) / q11EdgeS002G035082F01LogDown)) = N3.frac (-18993315522486608743888337199585642219654382488361193864292228920447667466782831615510829204234500244179539291719359982260844110999321546894728366200939626613427) (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18993315522486608743888337199585642219654382488361193864292228920447667466782831615510829204234500244179539291719359982260844110999321546894728366200939626613427 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240) * (32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 : Int) = (89607549242097877642529991936243776114563879157910546443610838918185810729826290901214573686788061710149831717324323245211330441791137707713340537492104714078922047257998430653 : Int) * 345740629821549398223627239526160433658414115269766469858975910856356786039612040278087912942760737153053196857389469846457413544074741876804326304015054001930240 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) + ((q11EdgeS002G035082F01LogUp - q11EdgeS002G035082F01LogDown) / q11EdgeS002G035082F01LogDown)) + ((q11EdgeS002G035082F01LogK : Rat) * L2.hi)) = N3.frac (89607549242097877642529991936243776114563879157910546443610838918185810729826290901214573686788061710149831717324323245211330441791137707713340537492104714078922047257998430653) (32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2988091696067 : Int) * 32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 ≤ (89607549242066195924446424324092927295371576596279809723822400857367798860748455307192576199142802106212843724235842027855642928067209981293180083910257167000512155632016125507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19507282928708435896529279288483103017087620388475445439964813707461155647362858681365598930809006192502727819583601085743836271448072457006815811674868656632696216882283282432 rfl
  have hInt115 : (89607549242066195924446424324092927295371576596279809723822400857367798860748455307192576199142802106212843724235842027855642928067209981293180083910257167000512155632016125507 : Int) * 1099511627776 < ((2988091696067 : Int)+1) * 32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13465112951184809631084097283759675156207793131361597355118795955201043949005171893250634221843804586406306609717610256729900829541721499445012792452543567367303783117716717567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) + ((q11EdgeS002G035082F01LogK : Rat) * L2.lo))) = N3.frac (2988091696067) 1099511627776 := root129_rdn_cert (2988091696067 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2988091696069 : Int)-1) * 32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 < (89607549242097877642529991936243776114563879157910546443610838918185810729826290901214573686788061710149831717324323245211330441791137707713340537492104714078922047257998430653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21369304469618950802249124366456423951898098677318725239446320314658170077033180498571202153010921828877114280636430329464213126867700121434673341202709480056251922933484617727 rfl
  have hInt119 : (89607549242097877642529991936243776114563879157910546443610838918185810729826290901214573686788061710149831717324323245211330441791137707713340537492104714078922047257998430653 : Int) * 1099511627776 ≤ (2988091696069 : Int) * 32972395879893245527613376572242778173295413519837042795083609662662199596368030574616233152652810778909034429301211342473737100989793956451828604127412224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11603091410274294725364252205786354221397314842518317555637289348004029519334850076045030999641888950031920148664781013009523974122093835017155262924702743943748077066515382272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) + ((q11EdgeS002G035082F01LogUp - q11EdgeS002G035082F01LogDown) / q11EdgeS002G035082F01LogDown)) + ((q11EdgeS002G035082F01LogK : Rat) * L2.hi))) = N3.frac (2988091696069) 1099511627776 := root129_rup_cert (2988091696069 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082F01LogPositive.lo = N3.frac (2988091696067) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G035082F01LogPositive.hi = N3.frac (2988091696069) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2988091696067 : Int) * 1099511627776 = (2988091696067 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) + ((q11EdgeS002G035082F01LogK : Rat) * L2.lo))) = q11EdgeS002G035082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2988091696069 : Int) * 1099511627776 = (2988091696069 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082F01LogY * q11EdgeS002G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F01LogY) * q11EdgeS002G035082F01LogP6) / ((1 : Rat) - (q11EdgeS002G035082F01LogY ^ 2))))) + ((q11EdgeS002G035082F01LogUp - q11EdgeS002G035082F01LogDown) / q11EdgeS002G035082F01LogDown)) + ((q11EdgeS002G035082F01LogK : Rat) * L2.hi))) = q11EdgeS002G035082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082F01LogValue : QI := ⟨((2988091696067 : Rat) / 1099511627776), ((2988091696069 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082F01LogValue_exact : logI q11EdgeS002G035082F01LogArgument = q11EdgeS002G035082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082F01LogArgument q11EdgeS002G035082F01LogK q11EdgeS002G035082F01LogPositive q11EdgeS002G035082F01LogValue q11EdgeS002G035082F01LogK_exact q11EdgeS002G035082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F01LogArgument = N3.frac (384615992495547463677742717807234291479150601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (384615992495547463677742717807234291479150601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384615992495547463677742717807234291479150600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F01LogPositive.lo = N3.frac (2988091696067) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082F01LogPositive.hi = N3.frac (2988091696069) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G035082F01LogValue.lo = N3.frac (2988091696067) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082F01LogValue.hi = N3.frac (2988091696069) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2988091696067 : Int) * 1099511627776 = (2988091696067 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082F01LogPositive.lo = q11EdgeS002G035082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2988091696069 : Int) * 1099511627776 = (2988091696069 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G035082F01LogPositive.hi = q11EdgeS002G035082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082F01AtanMagnitude : Rat := ((19585242638266130530301 : Rat) / 1016987362650000000000)
def q11EdgeS002G035082F01AtanReduced : Rat := ((1016987362650000000000 : Rat) / 19585242638266130530301)
def q11EdgeS002G035082F01AtanRatio : Rat := ((1016987362650000000000 : Rat) / 19585242638266130530301)
def q11EdgeS002G035082F01AtanDown : Rat := ((57093468341 : Rat) / 1099511627776)
def q11EdgeS002G035082F01AtanUp : Rat := ((28546734171 : Rat) / 549755813888)
def q11EdgeS002G035082F01AtanIndex : Nat := 0
theorem q11EdgeS002G035082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082F01AtanArgument = q11EdgeS002G035082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082F01AtanArgument = N3.frac (19585242638266130530301) (1016987362650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (0 : Int) * 1016987362650000000000 ≤ (19585242638266130530301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19585242638266130530301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082F01AtanMagnitude = N3.frac (19585242638266130530301) (1016987362650000000000) := rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19585242638266130530301 : Int) * 1016987362650000000000 = (19585242638266130530301 : Int) * 1016987362650000000000 := rfl
  have hBridge11 : q11EdgeS002G035082F01AtanArgument = q11EdgeS002G035082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082F01AtanMagnitude = q11EdgeS002G035082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G035082F01AtanMagnitude = N3.frac (19585242638266130530301) (1016987362650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (1 : Int) * 1016987362650000000000 < (19585242638266130530301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18568255275616130530300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1016987362650000000000 * (19585242638266130530301 : Int) = (1016987362650000000000 : Int) * 1 * (19585242638266130530301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082F01AtanMagnitude) = N3.frac (1016987362650000000000) (19585242638266130530301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082F01AtanReduced = N3.frac (1016987362650000000000) (19585242638266130530301) := rfl
  have hInt14 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1016987362650000000000 : Int) * 19585242638266130530301 = (1016987362650000000000 : Int) * 19585242638266130530301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082F01AtanMagnitude) = q11EdgeS002G035082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082F01AtanIndex_exact : atIdx q11EdgeS002G035082F01AtanReduced = q11EdgeS002G035082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G035082F01AtanReduced = N3.frac (1016987362650000000000) (19585242638266130530301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19585242638266130530301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19585242638266130530300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1016987362650000000000 : Int) * 8 < (1 : Int) * 19585242638266130530301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11449343737066130530300 rfl
  have hBridge13 : q11EdgeS002G035082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082F01AtanIndex]
theorem q11EdgeS002G035082F01AtanRatio_exact : (q11EdgeS002G035082F01AtanReduced - (q11EdgeS002G035082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082F01AtanReduced * ((q11EdgeS002G035082F01AtanIndex : Rat) / 4)) = q11EdgeS002G035082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G035082F01AtanReduced = N3.frac (1016987362650000000000) (19585242638266130530301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1016987362650000000000 : Int) * 1 - (0 : Int) * 19585242638266130530301) * (19585242638266130530301 : Int) = (1016987362650000000000 : Int) * 19585242638266130530301 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082F01AtanReduced - ((q11EdgeS002G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1016987362650000000000) (19585242638266130530301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1016987362650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19585242638266130530301 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082F01AtanReduced * ((q11EdgeS002G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082F01AtanReduced * ((q11EdgeS002G035082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1016987362650000000000 : Int) * 1 * (19585242638266130530301 : Int) = (1016987362650000000000 : Int) * 19585242638266130530301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F01AtanReduced - ((q11EdgeS002G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F01AtanReduced * ((q11EdgeS002G035082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1016987362650000000000) (19585242638266130530301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082F01AtanRatio = N3.frac (1016987362650000000000) (19585242638266130530301) := rfl
  have hInt35 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19585242638266130530301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1016987362650000000000 : Int) * 19585242638266130530301 = (1016987362650000000000 : Int) * 19585242638266130530301 := rfl
  have hBridge38 : ((q11EdgeS002G035082F01AtanReduced - ((q11EdgeS002G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F01AtanReduced * ((q11EdgeS002G035082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082F01AtanDown_exact : rdn q11EdgeS002G035082F01AtanRatio = q11EdgeS002G035082F01AtanDown := by
  have hBridge1 : q11EdgeS002G035082F01AtanRatio = N3.frac (1016987362650000000000) (19585242638266130530301) := rfl
  have hInt2 : 0 < (19585242638266130530301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57093468341 : Int) * 19585242638266130530301 ≤ (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16272086402086315299359 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 < ((57093468341 : Int)+1) * 19585242638266130530301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3313156236179815230941 rfl
  have hBridge5 : (rdn q11EdgeS002G035082F01AtanRatio) = N3.frac (57093468341) 1099511627776 := root129_rdn_cert (57093468341 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57093468341 : Int) * 1099511627776 = (57093468341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082F01AtanRatio) = q11EdgeS002G035082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082F01AtanUp_exact : rup q11EdgeS002G035082F01AtanRatio = q11EdgeS002G035082F01AtanUp := by
  have hBridge1 : q11EdgeS002G035082F01AtanRatio = N3.frac (1016987362650000000000) (19585242638266130530301) := rfl
  have hInt2 : 0 < (19585242638266130530301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57093468342 : Int)-1) * 19585242638266130530301 < (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16272086402086315299358 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 ≤ (57093468342 : Int) * 19585242638266130530301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3313156236179815230942 rfl
  have hBridge5 : (rup q11EdgeS002G035082F01AtanRatio) = N3.frac (57093468342) 1099511627776 := root129_rup_cert (57093468342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F01AtanUp = N3.frac (28546734171) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57093468342 : Int) * 549755813888 = (28546734171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082F01AtanRatio) = q11EdgeS002G035082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082F01AtanH0 : Rat := ((1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G035082F01AtanH1 : Rat := ((351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G035082F01AtanH2 : Rat := ((174581681175312852762937262798069627614182971213939630199041910962541927499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G035082F01AtanH3 : Rat := ((144385898202851380443010685291223702678464244567055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G035082F01AtanH4 : Rat := ((13268847038616077998137407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G035082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F01AtanP1 : Rat := ((3259664127204769292281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G035082F01AtanP2 : Rat := ((10625410222185630361761037870435261606182961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G035082F01AtanP3 : Rat := ((34635268538093356556506742186731969863104067262865223257771024041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G035082F01AtanP4 : Rat := ((112899342389726886770773038050911414309987460741661687796471813605283111033424206727521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G035082F01AtanP5 : Rat := ((368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G035082F01AtanP6 : Rat := ((1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G035082F01AtanH6_exact : hsum (-q11EdgeS002G035082F01AtanDown ^ 2) 6 0 = q11EdgeS002G035082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge8 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (-3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082F01AtanH5_exact : hsum (-q11EdgeS002G035082F01AtanDown ^ 2) 5 1 = q11EdgeS002G035082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge8 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (-3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3259664127204769292281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH6)) = q11EdgeS002G035082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F01AtanDown ^ 2) 5 0 q11EdgeS002G035082F01AtanH6 q11EdgeS002G035082F01AtanH5 q11EdgeS002G035082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_afa0321a32e705f3 : q11EdgeS002G035082F01AtanH4 = N3.frac (13268847038616077998137407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanH4_exact : hsum (-q11EdgeS002G035082F01AtanDown ^ 2) 4 2 = q11EdgeS002G035082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge8 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (-3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F01AtanH4 = N3.frac (13268847038616077998137407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_afa0321a32e705f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3259664127204769292281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3259664127204769292281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH5) = N3.frac (-3259664127204769292281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3259664127204769292281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268847038616077998137407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH5)) = N3.frac (13268847038616077998137407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268847038616077998137407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268847038616077998137407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH5)) = q11EdgeS002G035082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F01AtanDown ^ 2) 4 1 q11EdgeS002G035082F01AtanH5 q11EdgeS002G035082F01AtanH4 q11EdgeS002G035082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_54a8cf9dd176df5b : q11EdgeS002G035082F01AtanH3 = N3.frac (144385898202851380443010685291223702678464244567055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanH3_exact : hsum (-q11EdgeS002G035082F01AtanDown ^ 2) 3 3 = q11EdgeS002G035082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge8 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (-3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F01AtanH3 = N3.frac (144385898202851380443010685291223702678464244567055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54a8cf9dd176df5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F01AtanH4 = N3.frac (13268847038616077998137407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_afa0321a32e705f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3259664127204769292281 : Int) * (13268847038616077998137407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43251984701144065593444735384045181067582455367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH4) = N3.frac (-43251984701144065593444735384045181067582455367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43251984701144065593444735384045181067582455367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144385898202851380443010685291223702678464244567055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH4)) = N3.frac (144385898202851380443010685291223702678464244567055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144385898202851380443010685291223702678464244567055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144385898202851380443010685291223702678464244567055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH4)) = q11EdgeS002G035082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F01AtanDown ^ 2) 3 2 q11EdgeS002G035082F01AtanH4 q11EdgeS002G035082F01AtanH3 q11EdgeS002G035082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_673afbacc9aa3a8b : q11EdgeS002G035082F01AtanH2 = N3.frac (174581681175312852762937262798069627614182971213939630199041910962541927499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanH2_exact : hsum (-q11EdgeS002G035082F01AtanDown ^ 2) 2 4 = q11EdgeS002G035082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge8 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (-3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F01AtanH2 = N3.frac (174581681175312852762937262798069627614182971213939630199041910962541927499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_673afbacc9aa3a8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F01AtanH3 = N3.frac (144385898202851380443010685291223702678464244567055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54a8cf9dd176df5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3259664127204769292281 : Int) * (144385898202851380443010685291223702678464244567055 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-67235647549439173161837955095861090547586915349329330999420593085486065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH3) = N3.frac (-67235647549439173161837955095861090547586915349329330999420593085486065) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-67235647549439173161837955095861090547586915349329330999420593085486065 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174581681175312852762937262798069627614182971213939630199041910962541927499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH3)) = N3.frac (174581681175312852762937262798069627614182971213939630199041910962541927499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174581681175312852762937262798069627614182971213939630199041910962541927499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174581681175312852762937262798069627614182971213939630199041910962541927499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH3)) = q11EdgeS002G035082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F01AtanDown ^ 2) 2 3 q11EdgeS002G035082F01AtanH3 q11EdgeS002G035082F01AtanH2 q11EdgeS002G035082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0fc10fc72a5ae7c5 : q11EdgeS002G035082F01AtanH1 = N3.frac (351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanH1_exact : hsum (-q11EdgeS002G035082F01AtanDown ^ 2) 1 5 = q11EdgeS002G035082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge8 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (-3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F01AtanH1 = N3.frac (351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0fc10fc72a5ae7c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F01AtanH2 = N3.frac (174581681175312852762937262798069627614182971213939630199041910962541927499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_673afbacc9aa3a8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3259664127204769292281 : Int) * (174581681175312852762937262798069627614182971213939630199041910962541927499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-569077643394267471452875423843469028752164855139870116436983000451842629073982654367759842335219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH2) = N3.frac (-569077643394267471452875423843469028752164855139870116436983000451842629073982654367759842335219) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-569077643394267471452875423843469028752164855139870116436983000451842629073982654367759842335219 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH2)) = N3.frac (351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH2)) = q11EdgeS002G035082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F01AtanDown ^ 2) 1 4 q11EdgeS002G035082F01AtanH2 q11EdgeS002G035082F01AtanH1 q11EdgeS002G035082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_962d6bdf9a1ffb50 : q11EdgeS002G035082F01AtanH0 = N3.frac (1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanH0_exact : hsum (-q11EdgeS002G035082F01AtanDown ^ 2) 0 6 = q11EdgeS002G035082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge8 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (-3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F01AtanH0 = N3.frac (1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_962d6bdf9a1ffb50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F01AtanH1 = N3.frac (351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0fc10fc72a5ae7c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3259664127204769292281 : Int) * (351868783283555896123725706094132629880694081333707836924824882290214412124731708099420984502199821 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1146974050352596345322597341937149482852129334171926792422386470915129272887808134013645710017362419681916993433814881701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH1) = N3.frac (-1146974050352596345322597341937149482852129334171926792422386470915129272887808134013645710017362419681916993433814881701) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1146974050352596345322597341937149482852129334171926792422386470915129272887808134013645710017362419681916993433814881701 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH1)) = N3.frac (1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F01AtanDown ^ 2)) * q11EdgeS002G035082F01AtanH1)) = q11EdgeS002G035082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F01AtanDown ^ 2) 0 5 q11EdgeS002G035082F01AtanH1 q11EdgeS002G035082F01AtanH0 q11EdgeS002G035082F01AtanH1_exact hBridge33
theorem q11EdgeS002G035082F01AtanP0_exact : (q11EdgeS002G035082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7405e004ac2071a5 : q11EdgeS002G035082F01AtanP1 = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanP1_exact : (q11EdgeS002G035082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G035082F01AtanP1 = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7405e004ac2071a5
  have hBridge2 : q11EdgeS002G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge10 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3259664127204769292281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F01AtanP0 * (q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3259664127204769292281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3259664127204769292281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F01AtanP0 * (q11EdgeS002G035082F01AtanDown ^ 2)) = q11EdgeS002G035082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01AtanDown ^ 2) 0 q11EdgeS002G035082F01AtanP0 q11EdgeS002G035082F01AtanP1 q11EdgeS002G035082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd224292e3df7ef0 : q11EdgeS002G035082F01AtanP2 = N3.frac (10625410222185630361761037870435261606182961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanP2_exact : (q11EdgeS002G035082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G035082F01AtanP2 = N3.frac (10625410222185630361761037870435261606182961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd224292e3df7ef0
  have hBridge2 : q11EdgeS002G035082F01AtanP1 = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7405e004ac2071a5
  have hBridge3 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge10 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3259664127204769292281 : Int) * (3259664127204769292281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10625410222185630361761037870435261606182961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F01AtanP1 * (q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (10625410222185630361761037870435261606182961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10625410222185630361761037870435261606182961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10625410222185630361761037870435261606182961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F01AtanP1 * (q11EdgeS002G035082F01AtanDown ^ 2)) = q11EdgeS002G035082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01AtanDown ^ 2) 1 q11EdgeS002G035082F01AtanP1 q11EdgeS002G035082F01AtanP2 q11EdgeS002G035082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_65ec4f70ccfe2123 : q11EdgeS002G035082F01AtanP3 = N3.frac (34635268538093356556506742186731969863104067262865223257771024041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanP3_exact : (q11EdgeS002G035082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G035082F01AtanP3 = N3.frac (34635268538093356556506742186731969863104067262865223257771024041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65ec4f70ccfe2123
  have hBridge2 : q11EdgeS002G035082F01AtanP2 = N3.frac (10625410222185630361761037870435261606182961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd224292e3df7ef0
  have hBridge3 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge10 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10625410222185630361761037870435261606182961 : Int) * (3259664127204769292281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34635268538093356556506742186731969863104067262865223257771024041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F01AtanP2 * (q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (34635268538093356556506742186731969863104067262865223257771024041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34635268538093356556506742186731969863104067262865223257771024041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34635268538093356556506742186731969863104067262865223257771024041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F01AtanP2 * (q11EdgeS002G035082F01AtanDown ^ 2)) = q11EdgeS002G035082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01AtanDown ^ 2) 2 q11EdgeS002G035082F01AtanP2 q11EdgeS002G035082F01AtanP3 q11EdgeS002G035082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fa7579b882ab083 : q11EdgeS002G035082F01AtanP4 = N3.frac (112899342389726886770773038050911414309987460741661687796471813605283111033424206727521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanP4_exact : (q11EdgeS002G035082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G035082F01AtanP4 = N3.frac (112899342389726886770773038050911414309987460741661687796471813605283111033424206727521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fa7579b882ab083
  have hBridge2 : q11EdgeS002G035082F01AtanP3 = N3.frac (34635268538093356556506742186731969863104067262865223257771024041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65ec4f70ccfe2123
  have hBridge3 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge10 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34635268538093356556506742186731969863104067262865223257771024041 : Int) * (3259664127204769292281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (112899342389726886770773038050911414309987460741661687796471813605283111033424206727521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F01AtanP3 * (q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (112899342389726886770773038050911414309987460741661687796471813605283111033424206727521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112899342389726886770773038050911414309987460741661687796471813605283111033424206727521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (112899342389726886770773038050911414309987460741661687796471813605283111033424206727521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F01AtanP3 * (q11EdgeS002G035082F01AtanDown ^ 2)) = q11EdgeS002G035082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01AtanDown ^ 2) 3 q11EdgeS002G035082F01AtanP3 q11EdgeS002G035082F01AtanP4 q11EdgeS002G035082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_df1db342df3e926c : q11EdgeS002G035082F01AtanP5 = N3.frac (368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanP5_exact : (q11EdgeS002G035082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G035082F01AtanP5 = N3.frac (368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df1db342df3e926c
  have hBridge2 : q11EdgeS002G035082F01AtanP4 = N3.frac (112899342389726886770773038050911414309987460741661687796471813605283111033424206727521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fa7579b882ab083
  have hBridge3 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge10 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112899342389726886770773038050911414309987460741661687796471813605283111033424206727521 : Int) * (3259664127204769292281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F01AtanP4 * (q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F01AtanP4 * (q11EdgeS002G035082F01AtanDown ^ 2)) = q11EdgeS002G035082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01AtanDown ^ 2) 4 q11EdgeS002G035082F01AtanP4 q11EdgeS002G035082F01AtanP5 q11EdgeS002G035082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa8a0d9eed61107c : q11EdgeS002G035082F01AtanP6 = N3.frac (1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanP6_exact : (q11EdgeS002G035082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G035082F01AtanP6 = N3.frac (1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa8a0d9eed61107c
  have hBridge2 : q11EdgeS002G035082F01AtanP5 = N3.frac (368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df1db342df3e926c
  have hBridge3 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57093468341 : Int) * (57093468341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3259664127204769292281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F01AtanDown ^ 2) = (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanDown) := pow_two q11EdgeS002G035082F01AtanDown
  have hBridge10 : (q11EdgeS002G035082F01AtanDown ^ 2) = N3.frac (3259664127204769292281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368013936372801504574214422082290553358061997554696326366487183157787402355329154372088484686815314175565401 : Int) * (3259664127204769292281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F01AtanP5 * (q11EdgeS002G035082F01AtanDown ^ 2)) = N3.frac (1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F01AtanP5 * (q11EdgeS002G035082F01AtanDown ^ 2)) = q11EdgeS002G035082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F01AtanDown ^ 2) 5 q11EdgeS002G035082F01AtanP5 q11EdgeS002G035082F01AtanP6 q11EdgeS002G035082F01AtanP5_exact hBridge19
def q11EdgeS002G035082F01AtanSeries : QI := ⟨((88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Rat) / (495 * 2 ^ 520)), ((88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS002G035082F01AtanShifted : QI := ⟨((88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Rat) / (495 * 2 ^ 520)), ((88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS002G035082F01AtanPositive : QI := ⟨((49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877 : Rat) / (9441375732421875 * 2 ^ 520)), ((49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739 : Rat) / (9441375732421875 * 2 ^ 520))⟩
def q11EdgeS002G035082F01AtanValue : QI := ⟨((1670066589275 : Rat) / 1099511627776), ((1670066589277 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_16290c2644ee82cb : q11EdgeS002G035082F01AtanSeries.lo = N3.frac (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f86ecc7ca51c4204 : q11EdgeS002G035082F01AtanSeries.hi = N3.frac (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanSeries_exact : atser q11EdgeS002G035082F01AtanRatio = q11EdgeS002G035082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082F01AtanRatio q11EdgeS002G035082F01AtanDown q11EdgeS002G035082F01AtanUp q11EdgeS002G035082F01AtanH0 q11EdgeS002G035082F01AtanP6 q11EdgeS002G035082F01AtanSeries
    q11EdgeS002G035082F01AtanDown_exact q11EdgeS002G035082F01AtanUp_exact q11EdgeS002G035082F01AtanH0_exact q11EdgeS002G035082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F01AtanDown = N3.frac (57093468341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082F01AtanUp = N3.frac (28546734171) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082F01AtanH0 = N3.frac (1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_962d6bdf9a1ffb50
  have hBridge7 : q11EdgeS002G035082F01AtanP6 = N3.frac (1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa8a0d9eed61107c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57093468341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57093468341 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (57093468341 : Int) * (1277066715602667155534357392799553728310352238116293712058753995016705443625448583207660804163650864141090153133076194339419 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (72912168096605727979661356743580622146215610929451108525683841146393544011751908947289886351184001594816622815130127661458382084833879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanH0) = N3.frac (72912168096605727979661356743580622146215610929451108525683841146393544011751908947289886351184001594816622815130127661458382084833879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57093468341 : Int) * (1199601826705839516252796689136633030223588134625547558660518845282654356881459100918100187032979465441553995397553121145799969681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (68489428914835616741005802723931976534405325315666945430174173059779103721057300668153877062233591833090466622072258831003468214100933369221 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanP6) = N3.frac (68489428914835616741005802723931976534405325315666945430174173059779103721057300668153877062233591833090466622072258831003468214100933369221) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68489428914835616741005802723931976534405325315666945430174173059779103721057300668153877062233591833090466622072258831003468214100933369221 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5268417608833508980077369440302459733415794255051303494628782543059931055465946205242605927864122448699266663236327602384882170315456413017 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanP6) / (13 : Rat)) = N3.frac (5268417608833508980077369440302459733415794255051303494628782543059931055465946205242605927864122448699266663236327602384882170315456413017) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((72912168096605727979661356743580622146215610929451108525683841146393544011751908947289886351184001594816622815130127661458382084833879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (5268417608833508980077369440302459733415794255051303494628782543059931055465946205242605927864122448699266663236327602384882170315456413017 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanH0) - ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanP6) / (13 : Rat))) = N3.frac (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((72912168096605727979661356743580622146215610929451108525683841146393544011751908947289886351184001594816622815130127661458382084833879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (5268417608833508980077369440302459733415794255051303494628782543059931055465946205242605927864122448699266663236327602384882170315456413017 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (88145402576068699129024791426067916815732743995078998231888238813606427015155470203853055568404320782144405790506424353394336098478937877174454710276519780119 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanH0) + ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanP6) / (13 : Rat))) = N3.frac (88145402576068699129024791426067916815732743995078998231888238813606427015155470203853055568404320782144405790506424353394336098478937877174454710276519780119) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28546734171 : Int) * 1099511627776 - (57093468341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G035082F01AtanUp - q11EdgeS002G035082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((88145402576068699129024791426067916815732743995078998231888238813606427015155470203853055568404320782144405790506424353394336098478937877174454710276519780119 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 520 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Int) * ((495 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanH0) + ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F01AtanUp - q11EdgeS002G035082F01AtanDown)) = N3.frac (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082F01AtanSeries.lo = N3.frac (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16290c2644ee82cb
  have hBridge52 : q11EdgeS002G035082F01AtanSeries.hi = N3.frac (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f86ecc7ca51c4204
  have hInt53 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanH0) - ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanP6) / (13 : Rat))) = q11EdgeS002G035082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanH0) + ((q11EdgeS002G035082F01AtanDown * q11EdgeS002G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F01AtanUp - q11EdgeS002G035082F01AtanDown)) = q11EdgeS002G035082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1a1794a07a2ebbe2 : q11EdgeS002G035082F01AtanShifted.lo = N3.frac (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eab63bd303ebcdb5 : q11EdgeS002G035082F01AtanShifted.hi = N3.frac (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanShifted_exact : atanS q11EdgeS002G035082F01AtanReduced = q11EdgeS002G035082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082F01AtanReduced q11EdgeS002G035082F01AtanRatio q11EdgeS002G035082F01AtanIndex q11EdgeS002G035082F01AtanSeries q11EdgeS002G035082F01AtanShifted
    q11EdgeS002G035082F01AtanIndex_exact q11EdgeS002G035082F01AtanRatio_exact q11EdgeS002G035082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F01AtanSeries.lo = N3.frac (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16290c2644ee82cb
  have hBridge5 : q11EdgeS002G035082F01AtanSeries.hi = N3.frac (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f86ecc7ca51c4204
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Int) * 1) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Int) * 1 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082F01AtanSeries.lo) = N3.frac (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Int) * 1) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Int) * 1 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082F01AtanSeries.hi) = N3.frac (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082F01AtanShifted.lo = N3.frac (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a1794a07a2ebbe2
  have hBridge17 : q11EdgeS002G035082F01AtanShifted.hi = N3.frac (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eab63bd303ebcdb5
  have hInt18 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082F01AtanSeries.lo) = q11EdgeS002G035082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082F01AtanSeries.hi) = q11EdgeS002G035082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2023d79f03f19bff : q11EdgeS002G035082F01AtanPositive.lo = N3.frac (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78cf7100741a2b6e : q11EdgeS002G035082F01AtanPositive.hi = N3.frac (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F01AtanPositive_exact : atanP q11EdgeS002G035082F01AtanMagnitude = q11EdgeS002G035082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082F01AtanMagnitude q11EdgeS002G035082F01AtanReduced q11EdgeS002G035082F01AtanShifted q11EdgeS002G035082F01AtanPositive
    q11EdgeS002G035082F01AtanReduced_exact q11EdgeS002G035082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F01AtanMagnitude = N3.frac (19585242638266130530301) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (1 : Int) * 1016987362650000000000 < (19585242638266130530301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18568255275616130530300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082F01AtanShifted.lo = N3.frac (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a1794a07a2ebbe2
  have hBridge24 : q11EdgeS002G035082F01AtanShifted.hi = N3.frac (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eab63bd303ebcdb5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 520 : Nat) : Int) - (88145402577613964661431207580601807444480361316424554312507399533281709710170029214568839550363872303160834316230538684299432376812184625135702411503133417239 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877 : Int) * 100000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F01AtanShifted.hi) = N3.frac (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 520 : Nat) : Int) - (88145402576068693913291358680894026539136998095643862150251926312815967332660752574521310657117577591964537205025200141120339494514611516141106097974670893289 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739 : Int) * 200000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F01AtanShifted.lo) = N3.frac (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082F01AtanPositive.lo = N3.frac (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2023d79f03f19bff
  have hBridge46 : q11EdgeS002G035082F01AtanPositive.hi = N3.frac (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78cf7100741a2b6e
  have hInt47 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F01AtanShifted.hi) = q11EdgeS002G035082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F01AtanShifted.lo) = q11EdgeS002G035082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082F01AtanValue_exact : atanI q11EdgeS002G035082F01AtanArgument = q11EdgeS002G035082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082F01AtanArgument q11EdgeS002G035082F01AtanMagnitude q11EdgeS002G035082F01AtanPositive q11EdgeS002G035082F01AtanValue
    q11EdgeS002G035082F01AtanMagnitude_exact q11EdgeS002G035082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F01AtanArgument = N3.frac (19585242638266130530301) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (0 : Int) * 1016987362650000000000 ≤ (19585242638266130530301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19585242638266130530301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F01AtanPositive.lo = N3.frac (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2023d79f03f19bff
  have hBridge10 : q11EdgeS002G035082F01AtanPositive.hi = N3.frac (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78cf7100741a2b6e
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1670066589275 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) ≤ (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25541966494123916061205612276232531752622952580694356239201885035870452823682608245103076355281249149309158128467871009743439633275319392097827651279090676045195041205911552 rfl
  have hInt13 : (49222876305225722240457035028958816538021518695374416263538238829770355741697521952185044236879130439996677539573558145663870665164388219780690021015145500043353286560927877 : Int) * 1099511627776 < ((1670066589275 : Int)+1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6864600524047888451924965722360699854321803675131985176682699508281271760723669848241297558745202006484620044394973693247811206528945999130124771855731723954804958794088447 rfl
  have hBridge14 : (rdn q11EdgeS002G035082F01AtanPositive.lo) = N3.frac (1670066589275) 1099511627776 := root129_rdn_cert (1670066589275 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1670066589277 : Int)-1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) < (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25542076054138901809185332448963073701909779230691922460534924747291994156994651481642156567636177956814439263793104330800816647092457817755871886096909477207455529869246463 rfl
  have hInt17 : (49222876305255195941106964762313755243992921158517648919418716723683492849959296495390107838996685945285716477457390858885678089092544703827922358464755482928104804047695739 : Int) * 1099511627776 ≤ (1670066589277 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6864490964032902703945245549630157905034977025134418955349659796859730427411626611702217346390273198979338909069740372190434192711807573472080537037912922792544470130753536 rfl
  have hBridge18 : (rup q11EdgeS002G035082F01AtanPositive.hi) = N3.frac (1670066589277) 1099511627776 := root129_rup_cert (1670066589277 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082F01AtanValue.lo = N3.frac (1670066589275) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G035082F01AtanValue.hi = N3.frac (1670066589277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670066589275 : Int) * 1099511627776 = (1670066589275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082F01AtanPositive.lo) = q11EdgeS002G035082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670066589277 : Int) * 1099511627776 = (1670066589277 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082F01AtanPositive.hi) = q11EdgeS002G035082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082F01 : EV := ⟨⟨((935170971957 : Rat) / 549755813888), ((1870341943919 : Rat) / 1099511627776)⟩, ⟨((2988091696067 : Rat) / 2199023255552), ((2988091696069 : Rat) / 2199023255552)⟩, ⟨((1670066589275 : Rat) / 1099511627776), ((1670066589277 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G035082F01AtU_exact : edge q11EdgeS002G035082F01U q11EdgeS002G035082Y = q11EdgeS002G035082F01 := by
  refine q11Edge082_exact q11EdgeS002G035082F01U q11EdgeS002G035082Y q11EdgeS002G035082F01LogArgument q11EdgeS002G035082F01AtanArgument q11EdgeS002G035082F01LogValue q11EdgeS002G035082F01AtanValue q11EdgeS002G035082F01
    q11EdgeS002G035082F01LogArgument_exact q11EdgeS002G035082F01AtanArgument_exact q11EdgeS002G035082F01LogValue_exact q11EdgeS002G035082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F01U = N3.frac (19585242638266130530301) (5039444834987502245000) := rfl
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
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (19585242638266130530301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19585242638266130530301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082F01LogValue.lo = N3.frac (2988091696067) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082F01LogValue.hi = N3.frac (2988091696069) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2988091696067 : Int) * (2199023255552 : Int) = (2988091696067 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.lo) = N3.frac (2988091696067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2988091696069 : Int) * (2199023255552 : Int) = (2988091696069 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.hi) = N3.frac (2988091696069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082F01AtanValue.lo = N3.frac (1670066589275) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G035082F01AtanValue.hi = N3.frac (1670066589277) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2988091696067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (789068440515 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.lo) - (1 : Rat)) = N3.frac (789068440515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19585242638266130530301 : Int) * (789068440515 : Int) * (2216371277441785724006561742848000 : Int) = (3090819373136907976217608004709003 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.lo) - (1 : Rat))) = N3.frac (3090819373136907976217608004709003) (2216371277441785724006561742848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (1670066589275 : Int) * (8657700302506975484400631808 : Int) = (2653807212619785977466796875 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082F01AtanValue.lo) = N3.frac (2653807212619785977466796875) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2216371277441785724006561742848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3090819373136907976217608004709003 : Int) * 8657700302506975484400631808 + (2653807212619785977466796875 : Int) * 2216371277441785724006561742848000) * (2216371277441785724006561742848000 : Int) = (3770194019567573186449108004709003 : Int) * 2216371277441785724006561742848000 * 8657700302506975484400631808 := rfl
  have hBridge57 : ((q11EdgeS002G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F01AtanValue.lo)) = N3.frac (3770194019567573186449108004709003) (2216371277441785724006561742848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2988091696069 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (789068440517 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.hi) - (1 : Rat)) = N3.frac (789068440517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19585242638266130530301 : Int) * (789068440517 : Int) * (11081856387208928620032808714240000 : Int) = (15454096865723710366364572284605617 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.hi) - (1 : Rat))) = N3.frac (15454096865723710366364572284605617) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (1670066589277 : Int) * (8657700302506975484400631808 : Int) = (2653807212622964062975078125 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082F01AtanValue.hi) = N3.frac (2653807212622964062975078125) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15454096865723710366364572284605617 : Int) * 8657700302506975484400631808 + (2653807212622964062975078125 : Int) * 11081856387208928620032808714240000) * (11081856387208928620032808714240000 : Int) = (18850970097881104366972672284605617 : Int) * 11081856387208928620032808714240000 * 8657700302506975484400631808 := rfl
  have hBridge77 : ((q11EdgeS002G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F01AtanValue.hi)) = N3.frac (18850970097881104366972672284605617) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2216371277441785724006561742848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1870341943914 : Int) * 2216371277441785724006561742848000 ≤ (3770194019567573186449108004709003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457861848783301031035255104995328 rfl
  have hInt80 : (3770194019567573186449108004709003 : Int) * 1099511627776 < ((1870341943914 : Int)+1) * 2216371277441785724006561742848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1758509428658484692971306637852671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F01AtanValue.lo))) = N3.frac (1870341943914) 1099511627776 := root129_rdn_cert (1870341943914 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11081856387208928620032808714240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1870341943919 : Int)-1) * 11081856387208928620032808714240000 < (18850970097881104366972672284605617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5503045444396309426230925870497791 rfl
  have hInt84 : (18850970097881104366972672284605617 : Int) * 1099511627776 ≤ (1870341943919 : Int) * 11081856387208928620032808714240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5578810942812619193801882843742208 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F01AtanValue.hi))) = N3.frac (1870341943919) 1099511627776 := root129_rup_cert (1870341943919 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082F01.g.lo = N3.frac (935170971957) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1870341943914 : Int) * 549755813888 = (935170971957 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F01AtanValue.lo))) = q11EdgeS002G035082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082F01.g.hi = N3.frac (1870341943919) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1870341943919 : Int) * 1099511627776 = (1870341943919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F01AtanValue.hi))) = q11EdgeS002G035082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082F01.l.lo = N3.frac (2988091696067) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2988091696067 : Int) * 2199023255552 = (2988091696067 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.lo) = q11EdgeS002G035082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082F01.l.hi = N3.frac (2988091696069) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2988091696069 : Int) * 2199023255552 = (2988091696069 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F01LogValue.hi) = q11EdgeS002G035082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082F01.a.lo = N3.frac (1670066589275) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1670066589275 : Int) * 1099511627776 = (1670066589275 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G035082F01AtanValue.lo = q11EdgeS002G035082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082F01.a.hi = N3.frac (1670066589277) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1670066589277 : Int) * 1099511627776 = (1670066589277 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G035082F01AtanValue.hi = q11EdgeS002G035082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082F01_exact : edge (q11EdgeS002G035082X + frequencyEdge 1) q11EdgeS002G035082Y = q11EdgeS002G035082F01 := by
  rw [q11EdgeS002G035082F01U_exact]
  exact q11EdgeS002G035082F01AtU_exact

end Li2Lean.P0.Q11Data
end
