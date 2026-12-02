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
def q11EdgeS002G035082F02U : Rat := ((24624687473253632775301 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082F02LogArgument : Rat := ((607409496451204183993480346593452887555640601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082F02AtanArgument : Rat := ((24624687473253632775301 : Rat) / 1016987362650000000000)
theorem q11EdgeS002G035082F02U_exact : q11EdgeS002G035082X + frequencyEdge 2 = q11EdgeS002G035082F02U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 2 + (5 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (24624687473253632775301 : Int) * 5039444834987502245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G035082X + frequencyEdge 2) = N3.frac (24624687473253632775301) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082F02U = N3.frac (24624687473253632775301) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24624687473253632775301 : Int) * 5039444834987502245000 = (24624687473253632775301 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X + frequencyEdge 2) = q11EdgeS002G035082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082F02LogArgument_exact : q11EdgeS002G035082F02U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082F02LogArgument := by
  have hBridge1 : q11EdgeS002G035082F02U = N3.frac (24624687473253632775301) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24624687473253632775301 : Int) * (24624687473253632775301 : Int) * (25396004244882213731232465343880040025000000 : Int) = (606375233155414381378457846593452887555640601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082F02U * q11EdgeS002G035082F02U) = N3.frac (606375233155414381378457846593452887555640601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02U ^ 2) = (q11EdgeS002G035082F02U * q11EdgeS002G035082F02U) := pow_two q11EdgeS002G035082F02U
  have hBridge8 : (q11EdgeS002G035082F02U ^ 2) = N3.frac (606375233155414381378457846593452887555640601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((606375233155414381378457846593452887555640601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (607409496451204183993480346593452887555640601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082F02U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (607409496451204183993480346593452887555640601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082F02LogArgument = N3.frac (607409496451204183993480346593452887555640601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (607409496451204183993480346593452887555640601 : Int) * 25396004244882213731232465343880040025000000 = (607409496451204183993480346593452887555640601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082F02U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082F02AtanArgument_exact : q11EdgeS002G035082F02U / q11EdgeS002G035082Y = q11EdgeS002G035082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G035082F02U = N3.frac (24624687473253632775301) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24624687473253632775301 : Int) * 1007888966997500449 * (1016987362650000000000 : Int) = (24624687473253632775301 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082F02U / q11EdgeS002G035082Y) = N3.frac (24624687473253632775301) (1016987362650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082F02AtanArgument = N3.frac (24624687473253632775301) (1016987362650000000000) := rfl
  have hInt10 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24624687473253632775301 : Int) * 1016987362650000000000 = (24624687473253632775301 : Int) * 1016987362650000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082F02U / q11EdgeS002G035082Y) = q11EdgeS002G035082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082F02LogK : Int := 5
def q11EdgeS002G035082F02LogDown : Rat := ((821799806735 : Rat) / 1099511627776)
def q11EdgeS002G035082F02LogUp : Rat := ((51362487921 : Rat) / 68719476736)
def q11EdgeS002G035082F02LogY : Rat := ((-277711821041 : Rat) / 1921311434511)
theorem q11EdgeS002G035082F02LogK_exact : logRed q11EdgeS002G035082F02LogArgument = q11EdgeS002G035082F02LogK := by
  have hBridge1 : q11EdgeS002G035082F02LogArgument = N3.frac (607409496451204183993480346593452887555640601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12578469671733282153306898939625748446719401 : Int) * 607409496451204183993480346593452887555640601 + (-300845828176844833838242406211602558798734058 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082F02LogArgument.num = (607409496451204183993480346593452887555640601 : Int) ∧ q11EdgeS002G035082F02LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (12578469671733282153306898939625748446719401) (-300845828176844833838242406211602558798734058) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 607409496451204183993480346593452887555640601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (607409496451204183993480346593452887555640601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 607409496451204183993480346593452887555640601 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (607409496451204183993480346593452887555640601 : Int) * 1 * (406336067918115419699719445502080640400000000 : Int) = (607409496451204183993480346593452887555640601 : Int) * 25396004244882213731232465343880040025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082F02LogArgument / pow2z (4 : Int)) = N3.frac (607409496451204183993480346593452887555640601) (406336067918115419699719445502080640400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (406336067918115419699719445502080640400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406336067918115419699719445502080640399999999 rfl
  have hInt41 : (4 : Int) * 406336067918115419699719445502080640400000000 < (607409496451204183993480346593452887555640601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196884217681150873181563257772036101066921802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G035082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G035082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 607409496451204183993480346593452887555640601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G035082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G035082F02LogDown_exact : rdn (q11EdgeS002G035082F02LogArgument / pow2z q11EdgeS002G035082F02LogK) = q11EdgeS002G035082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogArgument = N3.frac (607409496451204183993480346593452887555640601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812672135836230839399438891004161280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607409496451204183993480346593452887555640601 : Int) * 1 * (812672135836230839399438891004161280800000000 : Int) = (607409496451204183993480346593452887555640601 : Int) * 25396004244882213731232465343880040025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F02LogArgument / pow2z q11EdgeS002G035082F02LogK) = N3.frac (607409496451204183993480346593452887555640601) (812672135836230839399438891004161280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812672135836230839399438891004161280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821799806735 : Int) * 812672135836230839399438891004161280800000000 ≤ (607409496451204183993480346593452887555640601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 529836268707675959769570258459824787944933376 rfl
  have hInt18 : (607409496451204183993480346593452887555640601 : Int) * 1099511627776 < ((821799806735 : Int)+1) * 812672135836230839399438891004161280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282835867128554879629868632544336492855066623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082F02LogArgument / pow2z q11EdgeS002G035082F02LogK)) = N3.frac (821799806735) 1099511627776 := root129_rdn_cert (821799806735 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F02LogDown = N3.frac (821799806735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821799806735 : Int) * 1099511627776 = (821799806735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082F02LogArgument / pow2z q11EdgeS002G035082F02LogK)) = q11EdgeS002G035082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F02LogUp_exact : rup (q11EdgeS002G035082F02LogArgument / pow2z q11EdgeS002G035082F02LogK) = q11EdgeS002G035082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G035082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogArgument = N3.frac (607409496451204183993480346593452887555640601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812672135836230839399438891004161280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607409496451204183993480346593452887555640601 : Int) * 1 * (812672135836230839399438891004161280800000000 : Int) = (607409496451204183993480346593452887555640601 : Int) * 25396004244882213731232465343880040025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F02LogArgument / pow2z q11EdgeS002G035082F02LogK) = N3.frac (607409496451204183993480346593452887555640601) (812672135836230839399438891004161280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812672135836230839399438891004161280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821799806736 : Int)-1) * 812672135836230839399438891004161280800000000 < (607409496451204183993480346593452887555640601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529836268707675959769570258459824787944933375 rfl
  have hInt18 : (607409496451204183993480346593452887555640601 : Int) * 1099511627776 ≤ (821799806736 : Int) * 812672135836230839399438891004161280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282835867128554879629868632544336492855066624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082F02LogArgument / pow2z q11EdgeS002G035082F02LogK)) = N3.frac (821799806736) 1099511627776 := root129_rup_cert (821799806736 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082F02LogUp = N3.frac (51362487921) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821799806736 : Int) * 68719476736 = (51362487921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082F02LogArgument / pow2z q11EdgeS002G035082F02LogK)) = q11EdgeS002G035082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082F02LogY_exact : logCoordinate q11EdgeS002G035082F02LogDown = q11EdgeS002G035082F02LogY := by
  have hBridge1 : q11EdgeS002G035082F02LogDown = N3.frac (821799806735) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((821799806735 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277711821041 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082F02LogDown - (1 : Rat)) = N3.frac (-277711821041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((821799806735 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1921311434511 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082F02LogDown + (1 : Rat)) = N3.frac (1921311434511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-277711821041 : Int) * 1099511627776 * (1921311434511 : Int) = (-277711821041 : Int) * 1099511627776 * (1921311434511 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082F02LogDown - (1 : Rat)) / (q11EdgeS002G035082F02LogDown + (1 : Rat))) = N3.frac (-277711821041) (1921311434511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082F02LogDown = ((q11EdgeS002G035082F02LogDown - (1 : Rat)) / (q11EdgeS002G035082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082F02LogDown = N3.frac (-277711821041) (1921311434511) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt23 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-277711821041 : Int) * 1921311434511 = (-277711821041 : Int) * 1921311434511 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082F02LogDown = q11EdgeS002G035082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082F02LogH0 : Rat := ((37965805687368395065930777929785224641493911871705392723364691298800647008969612011063061737027243220486924355605779177577236 : Rat) / 37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055)
def q11EdgeS002G035082F02LogH1 : Rat := ((3447588509439549223068800617473609223624983704931689585589305807856469893639916918438063453122785501 : Rat) / 10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455)
def q11EdgeS002G035082F02LogH2 : Rat := ((561717618959616791310643984656545787990968609218980636712000132098464613536 : Rat) / 2766618610670215923612272396355065771971316656954273169234494177177981320855)
def q11EdgeS002G035082F02LogH3 : Rat := ((21767316392985804826929598813091305629925971036433 : Rat) / 149893829406637971699202911873203897266417786719051)
def q11EdgeS002G035082F02LogH4 : Rat := ((4588880956902562083645940 : Rat) / 40605813912209883059900331)
def q11EdgeS002G035082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F02LogP1 : Rat := ((77123855545908410323681 : Rat) / 3691437628382716641809121)
def q11EdgeS002G035082F02LogP2 : Rat := ((5948089094266147460184145482638460219189389761 : Rat) / 13626711764239815609018446533927627024219798792641)
def q11EdgeS002G035082F02LogP3 : Rat := ((458739564080375550042316412437739667063739530537679350505230877230241 : Rat) / 50302156557640289520223134479183014035842121035532239440627166857781478561)
def q11EdgeS002G035082F02LogP4 : Rat := ((35379763873327878446705064424544854454409827645911483209688857225137783221604703799571637121 : Rat) / 185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881)
def q11EdgeS002G035082F02LogP5 : Rat := ((2728623798214888318496927498240928278396796084827658107110386241746444187491752308076836314129964687371234684962401 : Rat) / 685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601)
def q11EdgeS002G035082F02LogP6 : Rat := ((210441987652652985571805054228070653877861076652570209684601212311789559766980617366128444417267596611507445846889801753538853755724918081 : Rat) / 2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721)
theorem q11EdgeS002G035082F02LogH6_exact : hsum (q11EdgeS002G035082F02LogY ^ 2) 6 0 = q11EdgeS002G035082F02LogH6 := by
  have hBridge1 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt2 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge6 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge8 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082F02LogH5_exact : hsum (q11EdgeS002G035082F02LogY ^ 2) 5 1 = q11EdgeS002G035082F02LogH5 := by
  have hBridge1 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt2 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge6 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge8 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77123855545908410323681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3691437628382716641809121 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH6)) = q11EdgeS002G035082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 5 0 q11EdgeS002G035082F02LogH6 q11EdgeS002G035082F02LogH5 q11EdgeS002G035082F02LogH6_exact hBridge32
theorem q11EdgeS002G035082F02LogH4_exact : hsum (q11EdgeS002G035082F02LogY ^ 2) 4 2 = q11EdgeS002G035082F02LogH4 := by
  have hBridge1 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt2 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge6 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge8 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogH4 = N3.frac (4588880956902562083645940) (40605813912209883059900331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40605813912209883059900331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77123855545908410323681 : Int) * (1 : Int) * (40605813912209883059900331 : Int) = (77123855545908410323681 : Int) * 3691437628382716641809121 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH5) = N3.frac (77123855545908410323681) (40605813912209883059900331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40605813912209883059900331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40605813912209883059900331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40605813912209883059900331 + (77123855545908410323681 : Int) * 9) * (40605813912209883059900331 : Int) = (4588880956902562083645940 : Int) * 9 * 40605813912209883059900331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH5)) = N3.frac (4588880956902562083645940) (40605813912209883059900331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40605813912209883059900331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40605813912209883059900331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4588880956902562083645940 : Int) * 40605813912209883059900331 = (4588880956902562083645940 : Int) * 40605813912209883059900331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH5)) = q11EdgeS002G035082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 4 1 q11EdgeS002G035082F02LogH5 q11EdgeS002G035082F02LogH4 q11EdgeS002G035082F02LogH5_exact hBridge32
theorem q11EdgeS002G035082F02LogH3_exact : hsum (q11EdgeS002G035082F02LogY ^ 2) 3 3 = q11EdgeS002G035082F02LogH3 := by
  have hBridge1 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt2 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge6 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge8 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogH3 = N3.frac (21767316392985804826929598813091305629925971036433) (149893829406637971699202911873203897266417786719051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F02LogH4 = N3.frac (4588880956902562083645940) (40605813912209883059900331) := rfl
  have hInt19 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40605813912209883059900331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149893829406637971699202911873203897266417786719051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77123855545908410323681 : Int) * (4588880956902562083645940 : Int) * (149893829406637971699202911873203897266417786719051 : Int) = (353912192037523155614897116919320306152001505140 : Int) * 3691437628382716641809121 * 40605813912209883059900331 := rfl
  have hBridge23 : ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH4) = N3.frac (353912192037523155614897116919320306152001505140) (149893829406637971699202911873203897266417786719051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149893829406637971699202911873203897266417786719051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (149893829406637971699202911873203897266417786719051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149893829406637971699202911873203897266417786719051 + (353912192037523155614897116919320306152001505140 : Int) * 7) * (149893829406637971699202911873203897266417786719051 : Int) = (21767316392985804826929598813091305629925971036433 : Int) * 7 * 149893829406637971699202911873203897266417786719051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH4)) = N3.frac (21767316392985804826929598813091305629925971036433) (149893829406637971699202911873203897266417786719051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149893829406637971699202911873203897266417786719051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (149893829406637971699202911873203897266417786719051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21767316392985804826929598813091305629925971036433 : Int) * 149893829406637971699202911873203897266417786719051 = (21767316392985804826929598813091305629925971036433 : Int) * 149893829406637971699202911873203897266417786719051 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH4)) = q11EdgeS002G035082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 3 2 q11EdgeS002G035082F02LogH4 q11EdgeS002G035082F02LogH3 q11EdgeS002G035082F02LogH4_exact hBridge32
theorem q11EdgeS002G035082F02LogH2_exact : hsum (q11EdgeS002G035082F02LogY ^ 2) 2 4 = q11EdgeS002G035082F02LogH2 := by
  have hBridge1 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt2 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge6 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge8 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogH2 = N3.frac (561717618959616791310643984656545787990968609218980636712000132098464613536) (2766618610670215923612272396355065771971316656954273169234494177177981320855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F02LogH3 = N3.frac (21767316392985804826929598813091305629925971036433) (149893829406637971699202911873203897266417786719051) := rfl
  have hInt19 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (149893829406637971699202911873203897266417786719051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (553323722134043184722454479271013154394263331390854633846898835435596264171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77123855545908410323681 : Int) * (21767316392985804826929598813091305629925971036433 : Int) * (553323722134043184722454479271013154394263331390854633846898835435596264171 : Int) = (1678779365114721317637901077106526719341055565625200573020259332573669873 : Int) * 3691437628382716641809121 * 149893829406637971699202911873203897266417786719051 := rfl
  have hBridge23 : ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH3) = N3.frac (1678779365114721317637901077106526719341055565625200573020259332573669873) (553323722134043184722454479271013154394263331390854633846898835435596264171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (553323722134043184722454479271013154394263331390854633846898835435596264171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2766618610670215923612272396355065771971316656954273169234494177177981320855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 553323722134043184722454479271013154394263331390854633846898835435596264171 + (1678779365114721317637901077106526719341055565625200573020259332573669873 : Int) * 5) * (2766618610670215923612272396355065771971316656954273169234494177177981320855 : Int) = (561717618959616791310643984656545787990968609218980636712000132098464613536 : Int) * 5 * 553323722134043184722454479271013154394263331390854633846898835435596264171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH3)) = N3.frac (561717618959616791310643984656545787990968609218980636712000132098464613536) (2766618610670215923612272396355065771971316656954273169234494177177981320855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2766618610670215923612272396355065771971316656954273169234494177177981320855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2766618610670215923612272396355065771971316656954273169234494177177981320855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (561717618959616791310643984656545787990968609218980636712000132098464613536 : Int) * 2766618610670215923612272396355065771971316656954273169234494177177981320855 = (561717618959616791310643984656545787990968609218980636712000132098464613536 : Int) * 2766618610670215923612272396355065771971316656954273169234494177177981320855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH3)) = q11EdgeS002G035082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 2 3 q11EdgeS002G035082F02LogH3 q11EdgeS002G035082F02LogH2 q11EdgeS002G035082F02LogH3_exact hBridge32
theorem q11EdgeS002G035082F02LogH1_exact : hsum (q11EdgeS002G035082F02LogY ^ 2) 1 5 = q11EdgeS002G035082F02LogH1 := by
  have hBridge1 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt2 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge6 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge8 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogH1 = N3.frac (3447588509439549223068800617473609223624983704931689585589305807856469893639916918438063453122785501) (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F02LogH2 = N3.frac (561717618959616791310643984656545787990968609218980636712000132098464613536) (2766618610670215923612272396355065771971316656954273169234494177177981320855) := rfl
  have hInt19 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2766618610670215923612272396355065771971316656954273169234494177177981320855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77123855545908410323681 : Int) * (561717618959616791310643984656545787990968609218980636712000132098464613536 : Int) * (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 : Int) = (43321828502233108685654944005436858522016067138918490894933746556787322082221196654465362333946016 : Int) * 3691437628382716641809121 * 2766618610670215923612272396355065771971316656954273169234494177177981320855 := rfl
  have hBridge23 : ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH2) = N3.frac (43321828502233108685654944005436858522016067138918490894933746556787322082221196654465362333946016) (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 + (43321828502233108685654944005436858522016067138918490894933746556787322082221196654465362333946016 : Int) * 3) * (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 : Int) = (3447588509439549223068800617473609223624983704931689585589305807856469893639916918438063453122785501 : Int) * 3 * 10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH2)) = N3.frac (3447588509439549223068800617473609223624983704931689585589305807856469893639916918438063453122785501) (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3447588509439549223068800617473609223624983704931689585589305807856469893639916918438063453122785501 : Int) * 10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 = (3447588509439549223068800617473609223624983704931689585589305807856469893639916918438063453122785501 : Int) * 10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH2)) = q11EdgeS002G035082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 1 4 q11EdgeS002G035082F02LogH2 q11EdgeS002G035082F02LogH1 q11EdgeS002G035082F02LogH2_exact hBridge32
theorem q11EdgeS002G035082F02LogH0_exact : hsum (q11EdgeS002G035082F02LogY ^ 2) 0 6 = q11EdgeS002G035082F02LogH0 := by
  have hBridge1 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt2 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge6 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge8 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082F02LogH0 = N3.frac (37965805687368395065930777929785224641493911871705392723364691298800647008969612011063061737027243220486924355605779177577236) (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082F02LogH1 = N3.frac (3447588509439549223068800617473609223624983704931689585589305807856469893639916918438063453122785501) (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455) := rfl
  have hInt19 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77123855545908410323681 : Int) * (3447588509439549223068800617473609223624983704931689585589305807856469893639916918438063453122785501 : Int) * (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 : Int) = (265891318183749488183654037652072101853684498531439010251325881554391308212773455672290221359325857425546539192199743749181 : Int) * 3691437628382716641809121 * 10212800042811948343149437020404517095308902913378313284083116183899047714673087165350794272366518455 := rfl
  have hBridge23 : ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH1) = N3.frac (265891318183749488183654037652072101853684498531439010251325881554391308212773455672290221359325857425546539192199743749181) (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 + (265891318183749488183654037652072101853684498531439010251325881554391308212773455672290221359325857425546539192199743749181 : Int) * 1) * (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 : Int) = (37965805687368395065930777929785224641493911871705392723364691298800647008969612011063061737027243220486924355605779177577236 : Int) * 1 * 37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH1)) = N3.frac (37965805687368395065930777929785224641493911871705392723364691298800647008969612011063061737027243220486924355605779177577236) (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37965805687368395065930777929785224641493911871705392723364691298800647008969612011063061737027243220486924355605779177577236 : Int) * 37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 = (37965805687368395065930777929785224641493911871705392723364691298800647008969612011063061737027243220486924355605779177577236 : Int) * 37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082F02LogY ^ 2) * q11EdgeS002G035082F02LogH1)) = q11EdgeS002G035082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 0 5 q11EdgeS002G035082F02LogH1 q11EdgeS002G035082F02LogH0 q11EdgeS002G035082F02LogH1_exact hBridge32
theorem q11EdgeS002G035082F02LogP0_exact : (q11EdgeS002G035082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F02LogP0 := by
  have hBridge1 : q11EdgeS002G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082F02LogP1_exact : (q11EdgeS002G035082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F02LogP1 := by
  have hBridge1 : q11EdgeS002G035082F02LogP1 = N3.frac (77123855545908410323681) (3691437628382716641809121) := rfl
  have hBridge2 : q11EdgeS002G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt4 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge8 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge10 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77123855545908410323681 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1 * 3691437628382716641809121 := rfl
  have hBridge15 : (q11EdgeS002G035082F02LogP0 * (q11EdgeS002G035082F02LogY ^ 2)) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77123855545908410323681 : Int) * 3691437628382716641809121 = (77123855545908410323681 : Int) * 3691437628382716641809121 := rfl
  have hBridge19 : (q11EdgeS002G035082F02LogP0 * (q11EdgeS002G035082F02LogY ^ 2)) = q11EdgeS002G035082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 0 q11EdgeS002G035082F02LogP0 q11EdgeS002G035082F02LogP1 q11EdgeS002G035082F02LogP0_exact hBridge19
theorem q11EdgeS002G035082F02LogP2_exact : (q11EdgeS002G035082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F02LogP2 := by
  have hBridge1 : q11EdgeS002G035082F02LogP2 = N3.frac (5948089094266147460184145482638460219189389761) (13626711764239815609018446533927627024219798792641) := rfl
  have hBridge2 : q11EdgeS002G035082F02LogP1 = N3.frac (77123855545908410323681) (3691437628382716641809121) := rfl
  have hBridge3 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt4 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge8 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge10 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge9.trans hBridge8
  have hInt11 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13626711764239815609018446533927627024219798792641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77123855545908410323681 : Int) * (77123855545908410323681 : Int) * (13626711764239815609018446533927627024219798792641 : Int) = (5948089094266147460184145482638460219189389761 : Int) * 3691437628382716641809121 * 3691437628382716641809121 := rfl
  have hBridge15 : (q11EdgeS002G035082F02LogP1 * (q11EdgeS002G035082F02LogY ^ 2)) = N3.frac (5948089094266147460184145482638460219189389761) (13626711764239815609018446533927627024219798792641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13626711764239815609018446533927627024219798792641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13626711764239815609018446533927627024219798792641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5948089094266147460184145482638460219189389761 : Int) * 13626711764239815609018446533927627024219798792641 = (5948089094266147460184145482638460219189389761 : Int) * 13626711764239815609018446533927627024219798792641 := rfl
  have hBridge19 : (q11EdgeS002G035082F02LogP1 * (q11EdgeS002G035082F02LogY ^ 2)) = q11EdgeS002G035082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 1 q11EdgeS002G035082F02LogP1 q11EdgeS002G035082F02LogP2 q11EdgeS002G035082F02LogP1_exact hBridge19
theorem q11EdgeS002G035082F02LogP3_exact : (q11EdgeS002G035082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F02LogP3 := by
  have hBridge1 : q11EdgeS002G035082F02LogP3 = N3.frac (458739564080375550042316412437739667063739530537679350505230877230241) (50302156557640289520223134479183014035842121035532239440627166857781478561) := rfl
  have hBridge2 : q11EdgeS002G035082F02LogP2 = N3.frac (5948089094266147460184145482638460219189389761) (13626711764239815609018446533927627024219798792641) := rfl
  have hBridge3 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt4 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge8 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge10 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge9.trans hBridge8
  have hInt11 : (13626711764239815609018446533927627024219798792641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50302156557640289520223134479183014035842121035532239440627166857781478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5948089094266147460184145482638460219189389761 : Int) * (77123855545908410323681 : Int) * (50302156557640289520223134479183014035842121035532239440627166857781478561 : Int) = (458739564080375550042316412437739667063739530537679350505230877230241 : Int) * 13626711764239815609018446533927627024219798792641 * 3691437628382716641809121 := rfl
  have hBridge15 : (q11EdgeS002G035082F02LogP2 * (q11EdgeS002G035082F02LogY ^ 2)) = N3.frac (458739564080375550042316412437739667063739530537679350505230877230241) (50302156557640289520223134479183014035842121035532239440627166857781478561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50302156557640289520223134479183014035842121035532239440627166857781478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50302156557640289520223134479183014035842121035532239440627166857781478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (458739564080375550042316412437739667063739530537679350505230877230241 : Int) * 50302156557640289520223134479183014035842121035532239440627166857781478561 = (458739564080375550042316412437739667063739530537679350505230877230241 : Int) * 50302156557640289520223134479183014035842121035532239440627166857781478561 := rfl
  have hBridge19 : (q11EdgeS002G035082F02LogP2 * (q11EdgeS002G035082F02LogY ^ 2)) = q11EdgeS002G035082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 2 q11EdgeS002G035082F02LogP2 q11EdgeS002G035082F02LogP3 q11EdgeS002G035082F02LogP2_exact hBridge19
theorem q11EdgeS002G035082F02LogP4_exact : (q11EdgeS002G035082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F02LogP4 := by
  have hBridge1 : q11EdgeS002G035082F02LogP4 = N3.frac (35379763873327878446705064424544854454409827645911483209688857225137783221604703799571637121) (185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881) := rfl
  have hBridge2 : q11EdgeS002G035082F02LogP3 = N3.frac (458739564080375550042316412437739667063739530537679350505230877230241) (50302156557640289520223134479183014035842121035532239440627166857781478561) := rfl
  have hBridge3 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt4 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge8 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge10 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge9.trans hBridge8
  have hInt11 : (50302156557640289520223134479183014035842121035532239440627166857781478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (458739564080375550042316412437739667063739530537679350505230877230241 : Int) * (77123855545908410323681 : Int) * (185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881 : Int) = (35379763873327878446705064424544854454409827645911483209688857225137783221604703799571637121 : Int) * 50302156557640289520223134479183014035842121035532239440627166857781478561 * 3691437628382716641809121 := rfl
  have hBridge15 : (q11EdgeS002G035082F02LogP3 * (q11EdgeS002G035082F02LogY ^ 2)) = N3.frac (35379763873327878446705064424544854454409827645911483209688857225137783221604703799571637121) (185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35379763873327878446705064424544854454409827645911483209688857225137783221604703799571637121 : Int) * 185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881 = (35379763873327878446705064424544854454409827645911483209688857225137783221604703799571637121 : Int) * 185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881 := rfl
  have hBridge19 : (q11EdgeS002G035082F02LogP3 * (q11EdgeS002G035082F02LogY ^ 2)) = q11EdgeS002G035082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 3 q11EdgeS002G035082F02LogP3 q11EdgeS002G035082F02LogP4 q11EdgeS002G035082F02LogP3_exact hBridge19
theorem q11EdgeS002G035082F02LogP5_exact : (q11EdgeS002G035082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F02LogP5 := by
  have hBridge1 : q11EdgeS002G035082F02LogP5 = N3.frac (2728623798214888318496927498240928278396796084827658107110386241746444187491752308076836314129964687371234684962401) (685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601) := rfl
  have hBridge2 : q11EdgeS002G035082F02LogP4 = N3.frac (35379763873327878446705064424544854454409827645911483209688857225137783221604703799571637121) (185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881) := rfl
  have hBridge3 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt4 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge8 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge10 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge9.trans hBridge8
  have hInt11 : (185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35379763873327878446705064424544854454409827645911483209688857225137783221604703799571637121 : Int) * (77123855545908410323681 : Int) * (685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601 : Int) = (2728623798214888318496927498240928278396796084827658107110386241746444187491752308076836314129964687371234684962401 : Int) * 185687273505671788057262491280082129005616416606878423346965748798164503903147039370014441315754881 * 3691437628382716641809121 := rfl
  have hBridge15 : (q11EdgeS002G035082F02LogP4 * (q11EdgeS002G035082F02LogY ^ 2)) = N3.frac (2728623798214888318496927498240928278396796084827658107110386241746444187491752308076836314129964687371234684962401) (685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2728623798214888318496927498240928278396796084827658107110386241746444187491752308076836314129964687371234684962401 : Int) * 685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601 = (2728623798214888318496927498240928278396796084827658107110386241746444187491752308076836314129964687371234684962401 : Int) * 685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601 := rfl
  have hBridge19 : (q11EdgeS002G035082F02LogP4 * (q11EdgeS002G035082F02LogY ^ 2)) = q11EdgeS002G035082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 4 q11EdgeS002G035082F02LogP4 q11EdgeS002G035082F02LogP5 q11EdgeS002G035082F02LogP4_exact hBridge19
theorem q11EdgeS002G035082F02LogP6_exact : (q11EdgeS002G035082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F02LogP6 := by
  have hBridge1 : q11EdgeS002G035082F02LogP6 = N3.frac (210441987652652985571805054228070653877861076652570209684601212311789559766980617366128444417267596611507445846889801753538853755724918081) (2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721) := rfl
  have hBridge2 : q11EdgeS002G035082F02LogP5 = N3.frac (2728623798214888318496927498240928278396796084827658107110386241746444187491752308076836314129964687371234684962401) (685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601) := rfl
  have hBridge3 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hInt4 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge8 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge10 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge9.trans hBridge8
  have hInt11 : (685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2728623798214888318496927498240928278396796084827658107110386241746444187491752308076836314129964687371234684962401 : Int) * (77123855545908410323681 : Int) * (2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721 : Int) = (210441987652652985571805054228070653877861076652570209684601212311789559766980617366128444417267596611507445846889801753538853755724918081 : Int) * 685452988530629919595402252584239137084367770421344612965697553040841012741033428279832209375780315692025051207519626069601 * 3691437628382716641809121 := rfl
  have hBridge15 : (q11EdgeS002G035082F02LogP5 * (q11EdgeS002G035082F02LogY ^ 2)) = N3.frac (210441987652652985571805054228070653877861076652570209684601212311789559766980617366128444417267596611507445846889801753538853755724918081) (2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210441987652652985571805054228070653877861076652570209684601212311789559766980617366128444417267596611507445846889801753538853755724918081 : Int) * 2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721 = (210441987652652985571805054228070653877861076652570209684601212311789559766980617366128444417267596611507445846889801753538853755724918081 : Int) * 2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721 := rfl
  have hBridge19 : (q11EdgeS002G035082F02LogP5 * (q11EdgeS002G035082F02LogY ^ 2)) = q11EdgeS002G035082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02LogY ^ 2) 5 q11EdgeS002G035082F02LogP5 q11EdgeS002G035082F02LogP6 q11EdgeS002G035082F02LogP5_exact hBridge19
def q11EdgeS002G035082F02LogPositive : QI := ⟨((1745261040231 : Rat) / 549755813888), ((1745261040259 : Rat) / 549755813888)⟩
theorem q11EdgeS002G035082F02LogPositive_exact : logPos q11EdgeS002G035082F02LogArgument q11EdgeS002G035082F02LogK = q11EdgeS002G035082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082F02LogArgument q11EdgeS002G035082F02LogK q11EdgeS002G035082F02LogDown q11EdgeS002G035082F02LogUp q11EdgeS002G035082F02LogY q11EdgeS002G035082F02LogH0 q11EdgeS002G035082F02LogP6 q11EdgeS002G035082F02LogPositive
    q11EdgeS002G035082F02LogDown_exact q11EdgeS002G035082F02LogUp_exact q11EdgeS002G035082F02LogY_exact q11EdgeS002G035082F02LogH0_exact q11EdgeS002G035082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F02LogDown = N3.frac (821799806735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082F02LogUp = N3.frac (51362487921) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G035082F02LogY = N3.frac (-277711821041) (1921311434511) := rfl
  have hBridge7 : q11EdgeS002G035082F02LogH0 = N3.frac (37965805687368395065930777929785224641493911871705392723364691298800647008969612011063061737027243220486924355605779177577236) (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055) := rfl
  have hBridge8 : q11EdgeS002G035082F02LogP6 = N3.frac (210441987652652985571805054228070653877861076652570209684601212311789559766980617366128444417267596611507445846889801753538853755724918081) (2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (821799806735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821799806734 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1921311434511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921311434510 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-277711821041 : Int) * 1 < (0 : Int) * 1921311434511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277711821040 rfl
  have hBridge16 : q11EdgeS002G035082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082F02LogY) = N3.frac (277711821041) (1921311434511) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-277711821041) (1921311434511))
  have hInt18 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-277711821041 : Int) * (37965805687368395065930777929785224641493911871705392723364691298800647008969612011063061737027243220486924355605779177577236 : Int) * (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 : Int) = (-10543553034727831724789155596530426769204540636606073375465678769350735140089980812623549113278844372589445241524496392108693523987422676 : Int) * 1921311434511 * 37699914369184645577747123892133152539640227373173953713113365417246255700756838555390771515667917363061377816413579433828055 := rfl
  have hBridge22 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0) = N3.frac (-10543553034727831724789155596530426769204540636606073375465678769350735140089980812623549113278844372589445241524496392108693523987422676) (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10543553034727831724789155596530426769204540636606073375465678769350735140089980812623549113278844372589445241524496392108693523987422676 : Int) * (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 : Int) = (-21087106069455663449578311193060853538409081273212146750931357538701470280179961625247098226557688745178890483048992784217387047974845352 : Int) * 1 * 72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) = N3.frac (-21087106069455663449578311193060853538409081273212146750931357538701470280179961625247098226557688745178890483048992784217387047974845352) (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4861507684214116689083116979259279264256214500246915129199758764697834448210177367342269449437800498078140657450717976675547740943831117413519657399436608212431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277711821041 : Int) * (210441987652652985571805054228070653877861076652570209684601212311789559766980617366128444417267596611507445846889801753538853755724918081 : Int) * (4861507684214116689083116979259279264256214500246915129199758764697834448210177367342269449437800498078140657450717976675547740943831117413519657399436608212431 : Int) = (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321 : Int) * 1921311434511 * 2530306954349353981625551026959964830709310436422696840197829520311251925507006394783256768826139348946373599803976947120856785035441214295302630721 := rfl
  have hBridge32 : ((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) = N3.frac (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321) (4861507684214116689083116979259279264256214500246915129199758764697834448210177367342269449437800498078140657450717976675547740943831117413519657399436608212431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1921311434511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-277711821041 : Int) * (-277711821041 : Int) * (3691437628382716641809121 : Int) = (77123855545908410323681 : Int) * 1921311434511 * 1921311434511 := rfl
  have hBridge37 : (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) = N3.frac (77123855545908410323681) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082F02LogY ^ 2) = (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogY) := pow_two q11EdgeS002G035082F02LogY
  have hBridge39 : (q11EdgeS002G035082F02LogY ^ 2) = N3.frac (77123855545908410323681) (3691437628382716641809121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3691437628382716641809121 - (77123855545908410323681 : Int) * 1) * (3691437628382716641809121 : Int) = (3614313772836808231485440 : Int) * 1 * 3691437628382716641809121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2)) = N3.frac (3614313772836808231485440) (3691437628382716641809121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4861507684214116689083116979259279264256214500246915129199758764697834448210177367342269449437800498078140657450717976675547740943831117413519657399436608212431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3691437628382716641809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4759937983160568008820586991103628899720202174971482608919774635538538145814297984428090151354487574745578920832054572196879996486014921316377020476640030883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3614313772836808231485440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321 : Int) * 3691437628382716641809121 * (4759937983160568008820586991103628899720202174971482608919774635538538145814297984428090151354487574745578920832054572196879996486014921316377020476640030883840 : Int) = (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321 : Int) * 4861507684214116689083116979259279264256214500246915129199758764697834448210177367342269449437800498078140657450717976675547740943831117413519657399436608212431 * (3614313772836808231485440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))) = N3.frac (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321) (4759937983160568008820586991103628899720202174971482608919774635538538145814297984428090151354487574745578920832054572196879996486014921316377020476640030883840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4759937983160568008820586991103628899720202174971482608919774635538538145814297984428090151354487574745578920832054572196879996486014921316377020476640030883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321 : Int) * (2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920 : Int) = (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321 : Int) * 1 * 4759937983160568008820586991103628899720202174971482608919774635538538145814297984428090151354487574745578920832054572196879996486014921316377020476640030883840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2)))) = N3.frac (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321) (2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G035082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G035082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G035082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51362487921 : Int) * 1099511627776 - (821799806735 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G035082F02LogUp - q11EdgeS002G035082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821799806735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (821799806735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (821799806735 : Int) = (1 : Int) * 1099511627776 * (821799806735 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082F02LogUp - q11EdgeS002G035082F02LogDown) / q11EdgeS002G035082F02LogDown) = N3.frac (1) (821799806735) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26179658907383124048513228451069958948461111962343154349058760495461959801978638914354495832449681661100684064576300147082839980673082067240073612621520169861120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21087106069455663449578311193060853538409081273212146750931357538701470280179961625247098226557688745178890483048992784217387047974845352 : Int) * 2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920 - (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321 : Int) * 72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105) * (26179658907383124048513228451069958948461111962343154349058760495461959801978638914354495832449681661100684064576300147082839980673082067240073612621520169861120 : Int) = (-7621541790253290192393064810789019815860669948715117615486524575692007831543271181921638824116447588681146335320777343709788050774687021322393499380145752533019 : Int) * 72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 * 2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) = N3.frac (-7621541790253290192393064810789019815860669948715117615486524575692007831543271181921638824116447588681146335320777343709788050774687021322393499380145752533019) (26179658907383124048513228451069958948461111962343154349058760495461959801978638914354495832449681661100684064576300147082839980673082067240073612621520169861120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26179658907383124048513228451069958948461111962343154349058760495461959801978638914354495832449681661100684064576300147082839980673082067240073612621520169861120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (499337366244947892160667962094687632531378020521987044316458902272452541389057901656236569069856293890012437144781115476280974973165170044709656002455142400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7621541790253290192393064810789019815860669948715117615486524575692007831543271181921638824116447588681146335320777343709788050774687021322393499380145752533019 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 26179658907383124048513228451069958948461111962343154349058760495461959801978638914354495832449681661100684064576300147082839980673082067240073612621520169861120) * (499337366244947892160667962094687632531378020521987044316458902272452541389057901656236569069856293890012437144781115476280974973165170044709656002455142400000000000000000000 : Int) = (1585202064668942716852634246111482571460859958145994701385844058122821382146085839558686977146502013137769658582307619511760305757830369516433329178692529753395712630023120529 : Int) * 26179658907383124048513228451069958948461111962343154349058760495461959801978638914354495832449681661100684064576300147082839980673082067240073612621520169861120 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) + ((q11EdgeS002G035082F02LogK : Rat) * L2.lo)) = N3.frac (1585202064668942716852634246111482571460859958145994701385844058122821382146085839558686977146502013137769658582307619511760305757830369516433329178692529753395712630023120529) (499337366244947892160667962094687632531378020521987044316458902272452541389057901656236569069856293890012437144781115476280974973165170044709656002455142400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8726552969127708016171076150356652982820370654114384783019586831820653267326212971451498610816560553700228021525433382360946660224360689080024537540506723287040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21087106069455663449578311193060853538409081273212146750931357538701470280179961625247098226557688745178890483048992784217387047974845352 : Int) * 2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920 + (58442227614505897597991480275125257828432407991198161404617816926983348116459894870897959331027934320383133802270459311026750142650149179335057142321 : Int) * 72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105) * (8726552969127708016171076150356652982820370654114384783019586831820653267326212971451498610816560553700228021525433382360946660224360689080024537540506723287040 : Int) = (-2540513929655853728291311687877735749935971425496534879893388341596805286383212507786507045652230827799510593424116133353279315310699506061363405811591498467319 : Int) * 72433276557600013048416438984798788933756948046195058327683355061776341599764633033251076152938964021123260214993727103268427552167006105 * 2379968991580284004410293495551814449860101087485741304459887317769269072907148992214045075677243787372789460416027286098439998243007460658188510238320015441920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) = N3.frac (-2540513929655853728291311687877735749935971425496534879893388341596805286383212507786507045652230827799510593424116133353279315310699506061363405811591498467319) (8726552969127708016171076150356652982820370654114384783019586831820653267326212971451498610816560553700228021525433382360946660224360689080024537540506723287040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8726552969127708016171076150356652982820370654114384783019586831820653267326212971451498610816560553700228021525433382360946660224360689080024537540506723287040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821799806735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1745310593825541603234215230071330596564074130822876956603917366364130653465242594290299722163312110740045604305086676472189332044872137816004907508101344657408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2540513929655853728291311687877735749935971425496534879893388341596805286383212507786507045652230827799510593424116133353279315310699506061363405811591498467319 : Int) * 821799806735 + (1 : Int) * 8726552969127708016171076150356652982820370654114384783019586831820653267326212971451498610816560553700228021525433382360946660224360689080024537540506723287040) * (1745310593825541603234215230071330596564074130822876956603917366364130653465242594290299722163312110740045604305086676472189332044872137816004907508101344657408 : Int) = (-508102785929046979529915778317659598021133125063563281115173087214692300206587176906890650848716427131256207851296817756337895792568066598199319241286057571531 : Int) * 8726552969127708016171076150356652982820370654114384783019586831820653267326212971451498610816560553700228021525433382360946660224360689080024537540506723287040 * 821799806735 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) + ((q11EdgeS002G035082F02LogUp - q11EdgeS002G035082F02LogDown) / q11EdgeS002G035082F02LogDown)) = N3.frac (-508102785929046979529915778317659598021133125063563281115173087214692300206587176906890650848716427131256207851296817756337895792568066598199319241286057571531) (1745310593825541603234215230071330596564074130822876956603917366364130653465242594290299722163312110740045604305086676472189332044872137816004907508101344657408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1745310593825541603234215230071330596564074130822876956603917366364130653465242594290299722163312110740045604305086676472189332044872137816004907508101344657408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (166445788748315964053555987364895877510459340173995681438819634090817513796352633885412189689952097963337479048260371825426991657721723348236552000818380800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-508102785929046979529915778317659598021133125063563281115173087214692300206587176906890650848716427131256207851296817756337895792568066598199319241286057571531 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1745310593825541603234215230071330596564074130822876956603917366364130653465242594290299722163312110740045604305086676472189332044872137816004907508101344657408) * (166445788748315964053555987364895877510459340173995681438819634090817513796352633885412189689952097963337479048260371825426991657721723348236552000818380800000000000000000000 : Int) = (528400688231357888621639358476579913510598333922460843362931409084276306028051138533592711434771977250935704374908849128267935134412030540389999640833887756545305292765704997 : Int) * 1745310593825541603234215230071330596564074130822876956603917366364130653465242594290299722163312110740045604305086676472189332044872137816004907508101344657408 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) + ((q11EdgeS002G035082F02LogUp - q11EdgeS002G035082F02LogDown) / q11EdgeS002G035082F02LogDown)) + ((q11EdgeS002G035082F02LogK : Rat) * L2.hi)) = N3.frac (528400688231357888621639358476579913510598333922460843362931409084276306028051138533592711434771977250935704374908849128267935134412030540389999640833887756545305292765704997) (166445788748315964053555987364895877510459340173995681438819634090817513796352633885412189689952097963337479048260371825426991657721723348236552000818380800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (499337366244947892160667962094687632531378020521987044316458902272452541389057901656236569069856293890012437144781115476280974973165170044709656002455142400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3490522080462 : Int) * 499337366244947892160667962094687632531378020521987044316458902272452541389057901656236569069856293890012437144781115476280974973165170044709656002455142400000000000000000000 ≤ (1585202064668942716852634246111482571460859958145994701385844058122821382146085839558686977146502013137769658582307619511760305757830369516433329178692529753395712630023120529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294055918103392037259969970137415165696316033724123121559108496647435428888427116643588929238943548320432905865897381133290879485229720612990734688964068496243301355832213504 rfl
  have hInt115 : (1585202064668942716852634246111482571460859958145994701385844058122821382146085839558686977146502013137769658582307619511760305757830369516433329178692529753395712630023120529 : Int) * 1099511627776 < ((3490522080462 : Int)+1) * 499337366244947892160667962094687632531378020521987044316458902272452541389057901656236569069856293890012437144781115476280974973165170044709656002455142400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205281448141555854900697991957272466835061986797863922757350405625017112500630785012647639830912745569579531278883734342990095487935449431718921313491073903756698644167786495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) + ((q11EdgeS002G035082F02LogK : Rat) * L2.lo))) = N3.frac (3490522080462) 1099511627776 := root129_rdn_cert (3490522080462 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (166445788748315964053555987364895877510459340173995681438819634090817513796352633885412189689952097963337479048260371825426991657721723348236552000818380800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3490522080518 : Int)-1) * 166445788748315964053555987364895877510459340173995681438819634090817513796352633885412189689952097963337479048260371825426991657721723348236552000818380800000000000000000000 < (528400688231357888621639358476579913510598333922460843362931409084276306028051138533592711434771977250935704374908849128267935134412030540389999640833887756545305292765704997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154090476894370187154241458498342266328074096796610305900986826024681770138850074371331001508622179837463163035243932104520522428288626002289648550438547139688538239687196671 rfl
  have hInt119 : (528400688231357888621639358476579913510598333922460843362931409084276306028051138533592711434771977250935704374908849128267935134412030540389999640833887756545305292765704997 : Int) * 1099511627776 ≤ (3490522080518 : Int) * 166445788748315964053555987364895877510459340173995681438819634090817513796352633885412189689952097963337479048260371825426991657721723348236552000818380800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12355311853945776899314528866553611182385243377385375537832808066135743657502559514081188181329918125874316013016439720906469229433097345946903450379833660311461760312803328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) + ((q11EdgeS002G035082F02LogUp - q11EdgeS002G035082F02LogDown) / q11EdgeS002G035082F02LogDown)) + ((q11EdgeS002G035082F02LogK : Rat) * L2.hi))) = N3.frac (3490522080518) 1099511627776 := root129_rup_cert (3490522080518 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082F02LogPositive.lo = N3.frac (1745261040231) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G035082F02LogPositive.hi = N3.frac (1745261040259) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3490522080462 : Int) * 549755813888 = (1745261040231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) + ((q11EdgeS002G035082F02LogK : Rat) * L2.lo))) = q11EdgeS002G035082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3490522080518 : Int) * 549755813888 = (1745261040259 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082F02LogY * q11EdgeS002G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082F02LogY) * q11EdgeS002G035082F02LogP6) / ((1 : Rat) - (q11EdgeS002G035082F02LogY ^ 2))))) + ((q11EdgeS002G035082F02LogUp - q11EdgeS002G035082F02LogDown) / q11EdgeS002G035082F02LogDown)) + ((q11EdgeS002G035082F02LogK : Rat) * L2.hi))) = q11EdgeS002G035082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082F02LogValue : QI := ⟨((1745261040231 : Rat) / 549755813888), ((1745261040259 : Rat) / 549755813888)⟩
theorem q11EdgeS002G035082F02LogValue_exact : logI q11EdgeS002G035082F02LogArgument = q11EdgeS002G035082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082F02LogArgument q11EdgeS002G035082F02LogK q11EdgeS002G035082F02LogPositive q11EdgeS002G035082F02LogValue q11EdgeS002G035082F02LogK_exact q11EdgeS002G035082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F02LogArgument = N3.frac (607409496451204183993480346593452887555640601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (607409496451204183993480346593452887555640601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607409496451204183993480346593452887555640600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F02LogPositive.lo = N3.frac (1745261040231) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G035082F02LogPositive.hi = N3.frac (1745261040259) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G035082F02LogValue.lo = N3.frac (1745261040231) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G035082F02LogValue.hi = N3.frac (1745261040259) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1745261040231 : Int) * 549755813888 = (1745261040231 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G035082F02LogPositive.lo = q11EdgeS002G035082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745261040259 : Int) * 549755813888 = (1745261040259 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G035082F02LogPositive.hi = q11EdgeS002G035082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082F02AtanMagnitude : Rat := ((24624687473253632775301 : Rat) / 1016987362650000000000)
def q11EdgeS002G035082F02AtanReduced : Rat := ((1016987362650000000000 : Rat) / 24624687473253632775301)
def q11EdgeS002G035082F02AtanRatio : Rat := ((1016987362650000000000 : Rat) / 24624687473253632775301)
def q11EdgeS002G035082F02AtanDown : Rat := ((11352321037 : Rat) / 274877906944)
def q11EdgeS002G035082F02AtanUp : Rat := ((45409284149 : Rat) / 1099511627776)
def q11EdgeS002G035082F02AtanIndex : Nat := 0
theorem q11EdgeS002G035082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082F02AtanArgument = q11EdgeS002G035082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082F02AtanArgument = N3.frac (24624687473253632775301) (1016987362650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (0 : Int) * 1016987362650000000000 ≤ (24624687473253632775301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24624687473253632775301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082F02AtanMagnitude = N3.frac (24624687473253632775301) (1016987362650000000000) := rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24624687473253632775301 : Int) * 1016987362650000000000 = (24624687473253632775301 : Int) * 1016987362650000000000 := rfl
  have hBridge11 : q11EdgeS002G035082F02AtanArgument = q11EdgeS002G035082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082F02AtanMagnitude = q11EdgeS002G035082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G035082F02AtanMagnitude = N3.frac (24624687473253632775301) (1016987362650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt5 : (1 : Int) * 1016987362650000000000 < (24624687473253632775301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23607700110603632775300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1016987362650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1016987362650000000000 * (24624687473253632775301 : Int) = (1016987362650000000000 : Int) * 1 * (24624687473253632775301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082F02AtanMagnitude) = N3.frac (1016987362650000000000) (24624687473253632775301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082F02AtanReduced = N3.frac (1016987362650000000000) (24624687473253632775301) := rfl
  have hInt14 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1016987362650000000000 : Int) * 24624687473253632775301 = (1016987362650000000000 : Int) * 24624687473253632775301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082F02AtanMagnitude) = q11EdgeS002G035082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082F02AtanIndex_exact : atIdx q11EdgeS002G035082F02AtanReduced = q11EdgeS002G035082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G035082F02AtanReduced = N3.frac (1016987362650000000000) (24624687473253632775301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24624687473253632775301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24624687473253632775300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1016987362650000000000 : Int) * 8 < (1 : Int) * 24624687473253632775301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16488788572053632775300 rfl
  have hBridge13 : q11EdgeS002G035082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082F02AtanIndex]
theorem q11EdgeS002G035082F02AtanRatio_exact : (q11EdgeS002G035082F02AtanReduced - (q11EdgeS002G035082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082F02AtanReduced * ((q11EdgeS002G035082F02AtanIndex : Rat) / 4)) = q11EdgeS002G035082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G035082F02AtanReduced = N3.frac (1016987362650000000000) (24624687473253632775301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1016987362650000000000 : Int) * 1 - (0 : Int) * 24624687473253632775301) * (24624687473253632775301 : Int) = (1016987362650000000000 : Int) * 24624687473253632775301 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082F02AtanReduced - ((q11EdgeS002G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1016987362650000000000) (24624687473253632775301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1016987362650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24624687473253632775301 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082F02AtanReduced * ((q11EdgeS002G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082F02AtanReduced * ((q11EdgeS002G035082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1016987362650000000000 : Int) * 1 * (24624687473253632775301 : Int) = (1016987362650000000000 : Int) * 24624687473253632775301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F02AtanReduced - ((q11EdgeS002G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F02AtanReduced * ((q11EdgeS002G035082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1016987362650000000000) (24624687473253632775301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082F02AtanRatio = N3.frac (1016987362650000000000) (24624687473253632775301) := rfl
  have hInt35 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24624687473253632775301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1016987362650000000000 : Int) * 24624687473253632775301 = (1016987362650000000000 : Int) * 24624687473253632775301 := rfl
  have hBridge38 : ((q11EdgeS002G035082F02AtanReduced - ((q11EdgeS002G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082F02AtanReduced * ((q11EdgeS002G035082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082F02AtanDown_exact : rdn q11EdgeS002G035082F02AtanRatio = q11EdgeS002G035082F02AtanDown := by
  have hBridge1 : q11EdgeS002G035082F02AtanRatio = N3.frac (1016987362650000000000) (24624687473253632775301) := rfl
  have hInt2 : 0 < (24624687473253632775301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45409284148 : Int) * 24624687473253632775301 ≤ (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6252364199511054771452 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 < ((45409284148 : Int)+1) * 24624687473253632775301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18372323273742578003848 rfl
  have hBridge5 : (rdn q11EdgeS002G035082F02AtanRatio) = N3.frac (45409284148) 1099511627776 := root129_rdn_cert (45409284148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45409284148 : Int) * 274877906944 = (11352321037 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082F02AtanRatio) = q11EdgeS002G035082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082F02AtanUp_exact : rup q11EdgeS002G035082F02AtanRatio = q11EdgeS002G035082F02AtanUp := by
  have hBridge1 : q11EdgeS002G035082F02AtanRatio = N3.frac (1016987362650000000000) (24624687473253632775301) := rfl
  have hInt2 : 0 < (24624687473253632775301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45409284149 : Int)-1) * 24624687473253632775301 < (1016987362650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252364199511054771451 rfl
  have hInt4 : (1016987362650000000000 : Int) * 1099511627776 ≤ (45409284149 : Int) * 24624687473253632775301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18372323273742578003849 rfl
  have hBridge5 : (rup q11EdgeS002G035082F02AtanRatio) = N3.frac (45409284149) 1099511627776 := root129_rup_cert (45409284149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082F02AtanUp = N3.frac (45409284149) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45409284149 : Int) * 1099511627776 = (45409284149 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082F02AtanRatio) = q11EdgeS002G035082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082F02AtanH0 : Rat := ((8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G035082F02AtanH1 : Rat := ((37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G035082F02AtanH2 : Rat := ((298568176210794276771696196614944747180399097434958242824757655060636253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G035082F02AtanH3 : Rat := ((564441342528534785799007207044950604843938940079 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G035082F02AtanH4 : Rat := ((829976624248713542812175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G035082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082F02AtanP1 : Rat := ((128875192927112755369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G035082F02AtanP2 : Rat := ((16608815352000533567195872863899238326161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G035082F02AtanP3 : Rat := ((2140464282779860911982975318783744409712397471659532225908409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G035082F02AtanP4 : Rat := ((275852747396848607742068273910633704696930310475948039033311595305122837016997921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G035082F02AtanP5 : Rat := ((35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G035082F02AtanP6 : Rat := ((4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G035082F02AtanH6_exact : hsum (-q11EdgeS002G035082F02AtanDown ^ 2) 6 0 = q11EdgeS002G035082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge8 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (-128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082F02AtanH5_exact : hsum (-q11EdgeS002G035082F02AtanDown ^ 2) 5 1 = q11EdgeS002G035082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge8 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (-128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-128875192927112755369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH6)) = q11EdgeS002G035082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F02AtanDown ^ 2) 5 0 q11EdgeS002G035082F02AtanH6 q11EdgeS002G035082F02AtanH5 q11EdgeS002G035082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c37e15d9070820ea : q11EdgeS002G035082F02AtanH4 = N3.frac (829976624248713542812175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanH4_exact : hsum (-q11EdgeS002G035082F02AtanDown ^ 2) 4 2 = q11EdgeS002G035082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge8 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (-128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F02AtanH4 = N3.frac (829976624248713542812175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c37e15d9070820ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-128875192927112755369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-128875192927112755369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH5) = N3.frac (-128875192927112755369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-128875192927112755369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829976624248713542812175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH5)) = N3.frac (829976624248713542812175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829976624248713542812175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829976624248713542812175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH5)) = q11EdgeS002G035082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F02AtanDown ^ 2) 4 1 q11EdgeS002G035082F02AtanH5 q11EdgeS002G035082F02AtanH4 q11EdgeS002G035082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ae7a2af4ac028396 : q11EdgeS002G035082F02AtanH3 = N3.frac (564441342528534785799007207044950604843938940079) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanH3_exact : hsum (-q11EdgeS002G035082F02AtanDown ^ 2) 3 3 = q11EdgeS002G035082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge8 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (-128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F02AtanH3 = N3.frac (564441342528534785799007207044950604843938940079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ae7a2af4ac028396
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F02AtanH4 = N3.frac (829976624248713542812175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c37e15d9070820ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-128875192927112755369 : Int) * (829976624248713542812175 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-106963397575046728582005265292781309089817575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH4) = N3.frac (-106963397575046728582005265292781309089817575) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-106963397575046728582005265292781309089817575 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564441342528534785799007207044950604843938940079 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH4)) = N3.frac (564441342528534785799007207044950604843938940079) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564441342528534785799007207044950604843938940079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564441342528534785799007207044950604843938940079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH4)) = q11EdgeS002G035082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F02AtanDown ^ 2) 3 2 q11EdgeS002G035082F02AtanH4 q11EdgeS002G035082F02AtanH3 q11EdgeS002G035082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_029454850e5da9ad : q11EdgeS002G035082F02AtanH2 = N3.frac (298568176210794276771696196614944747180399097434958242824757655060636253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanH2_exact : hsum (-q11EdgeS002G035082F02AtanDown ^ 2) 2 4 = q11EdgeS002G035082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge8 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (-128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F02AtanH2 = N3.frac (298568176210794276771696196614944747180399097434958242824757655060636253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_029454850e5da9ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F02AtanH3 = N3.frac (564441342528534785799007207044950604843938940079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ae7a2af4ac028396
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-128875192927112755369 : Int) * (564441342528534785799007207044950604843938940079 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-72742486914403454314333333985783545777911984434324969143835076534151 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH3) = N3.frac (-72742486914403454314333333985783545777911984434324969143835076534151) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-72742486914403454314333333985783545777911984434324969143835076534151 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298568176210794276771696196614944747180399097434958242824757655060636253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH3)) = N3.frac (298568176210794276771696196614944747180399097434958242824757655060636253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298568176210794276771696196614944747180399097434958242824757655060636253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298568176210794276771696196614944747180399097434958242824757655060636253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH3)) = q11EdgeS002G035082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F02AtanDown ^ 2) 2 3 q11EdgeS002G035082F02AtanH3 q11EdgeS002G035082F02AtanH2 q11EdgeS002G035082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1e47bb35374829bd : q11EdgeS002G035082F02AtanH1 = N3.frac (37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanH1_exact : hsum (-q11EdgeS002G035082F02AtanDown ^ 2) 1 5 = q11EdgeS002G035082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge8 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (-128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F02AtanH1 = N3.frac (37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1e47bb35374829bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F02AtanH2 = N3.frac (298568176210794276771696196614944747180399097434958242824757655060636253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_029454850e5da9ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-128875192927112755369 : Int) * (298568176210794276771696196614944747180399097434958242824757655060636253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-38478031311062309403740087202243609357724387600669851988028101918128912140477319289081792357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH2) = N3.frac (-38478031311062309403740087202243609357724387600669851988028101918128912140477319289081792357) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-38478031311062309403740087202243609357724387600669851988028101918128912140477319289081792357 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH2)) = N3.frac (37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH2)) = q11EdgeS002G035082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F02AtanDown ^ 2) 1 4 q11EdgeS002G035082F02AtanH2 q11EdgeS002G035082F02AtanH1 q11EdgeS002G035082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a1a0e3ed768a53c : q11EdgeS002G035082F02AtanH0 = N3.frac (8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanH0_exact : hsum (-q11EdgeS002G035082F02AtanDown ^ 2) 0 6 = q11EdgeS002G035082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge8 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (-128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082F02AtanH0 = N3.frac (8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a1a0e3ed768a53c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082F02AtanH1 = N3.frac (37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1e47bb35374829bd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-128875192927112755369 : Int) * (37605946811350240564837136234603064806873411527345832059767847402150837507485985010980101716123 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-4846473650519502998570555554331779289972330845394189768204977861668196092220049334115506444525676941882679982114387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH1) = N3.frac (-4846473650519502998570555554331779289972330845394189768204977861668196092220049334115506444525676941882679982114387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-4846473650519502998570555554331779289972330845394189768204977861668196092220049334115506444525676941882679982114387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH1)) = N3.frac (8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082F02AtanDown ^ 2)) * q11EdgeS002G035082F02AtanH1)) = q11EdgeS002G035082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082F02AtanDown ^ 2) 0 5 q11EdgeS002G035082F02AtanH1 q11EdgeS002G035082F02AtanH0 q11EdgeS002G035082F02AtanH1_exact hBridge33
theorem q11EdgeS002G035082F02AtanP0_exact : (q11EdgeS002G035082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_704ab971bc4bda59 : q11EdgeS002G035082F02AtanP1 = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanP1_exact : (q11EdgeS002G035082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G035082F02AtanP1 = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_704ab971bc4bda59
  have hBridge2 : q11EdgeS002G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge10 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (128875192927112755369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F02AtanP0 * (q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128875192927112755369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (128875192927112755369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F02AtanP0 * (q11EdgeS002G035082F02AtanDown ^ 2)) = q11EdgeS002G035082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02AtanDown ^ 2) 0 q11EdgeS002G035082F02AtanP0 q11EdgeS002G035082F02AtanP1 q11EdgeS002G035082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_60a6d882f6948ae3 : q11EdgeS002G035082F02AtanP2 = N3.frac (16608815352000533567195872863899238326161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanP2_exact : (q11EdgeS002G035082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G035082F02AtanP2 = N3.frac (16608815352000533567195872863899238326161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_60a6d882f6948ae3
  have hBridge2 : q11EdgeS002G035082F02AtanP1 = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_704ab971bc4bda59
  have hBridge3 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge10 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128875192927112755369 : Int) * (128875192927112755369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (16608815352000533567195872863899238326161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F02AtanP1 * (q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (16608815352000533567195872863899238326161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16608815352000533567195872863899238326161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (16608815352000533567195872863899238326161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F02AtanP1 * (q11EdgeS002G035082F02AtanDown ^ 2)) = q11EdgeS002G035082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02AtanDown ^ 2) 1 q11EdgeS002G035082F02AtanP1 q11EdgeS002G035082F02AtanP2 q11EdgeS002G035082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09b6313e97bfd06c : q11EdgeS002G035082F02AtanP3 = N3.frac (2140464282779860911982975318783744409712397471659532225908409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanP3_exact : (q11EdgeS002G035082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G035082F02AtanP3 = N3.frac (2140464282779860911982975318783744409712397471659532225908409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_09b6313e97bfd06c
  have hBridge2 : q11EdgeS002G035082F02AtanP2 = N3.frac (16608815352000533567195872863899238326161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_60a6d882f6948ae3
  have hBridge3 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge10 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16608815352000533567195872863899238326161 : Int) * (128875192927112755369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2140464282779860911982975318783744409712397471659532225908409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F02AtanP2 * (q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (2140464282779860911982975318783744409712397471659532225908409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2140464282779860911982975318783744409712397471659532225908409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2140464282779860911982975318783744409712397471659532225908409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F02AtanP2 * (q11EdgeS002G035082F02AtanDown ^ 2)) = q11EdgeS002G035082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02AtanDown ^ 2) 2 q11EdgeS002G035082F02AtanP2 q11EdgeS002G035082F02AtanP3 q11EdgeS002G035082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b30cf2904e1c041 : q11EdgeS002G035082F02AtanP4 = N3.frac (275852747396848607742068273910633704696930310475948039033311595305122837016997921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanP4_exact : (q11EdgeS002G035082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G035082F02AtanP4 = N3.frac (275852747396848607742068273910633704696930310475948039033311595305122837016997921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b30cf2904e1c041
  have hBridge2 : q11EdgeS002G035082F02AtanP3 = N3.frac (2140464282779860911982975318783744409712397471659532225908409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_09b6313e97bfd06c
  have hBridge3 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge10 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2140464282779860911982975318783744409712397471659532225908409 : Int) * (128875192927112755369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (275852747396848607742068273910633704696930310475948039033311595305122837016997921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F02AtanP3 * (q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (275852747396848607742068273910633704696930310475948039033311595305122837016997921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (275852747396848607742068273910633704696930310475948039033311595305122837016997921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (275852747396848607742068273910633704696930310475948039033311595305122837016997921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F02AtanP3 * (q11EdgeS002G035082F02AtanDown ^ 2)) = q11EdgeS002G035082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02AtanDown ^ 2) 3 q11EdgeS002G035082F02AtanP3 q11EdgeS002G035082F02AtanP4 q11EdgeS002G035082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2844a4336c303ed : q11EdgeS002G035082F02AtanP5 = N3.frac (35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanP5_exact : (q11EdgeS002G035082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G035082F02AtanP5 = N3.frac (35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2844a4336c303ed
  have hBridge2 : q11EdgeS002G035082F02AtanP4 = N3.frac (275852747396848607742068273910633704696930310475948039033311595305122837016997921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b30cf2904e1c041
  have hBridge3 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge10 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (275852747396848607742068273910633704696930310475948039033311595305122837016997921 : Int) * (128875192927112755369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F02AtanP4 * (q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F02AtanP4 * (q11EdgeS002G035082F02AtanDown ^ 2)) = q11EdgeS002G035082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02AtanDown ^ 2) 4 q11EdgeS002G035082F02AtanP4 q11EdgeS002G035082F02AtanP5 q11EdgeS002G035082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_394ee6e7485b81d7 : q11EdgeS002G035082F02AtanP6 = N3.frac (4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanP6_exact : (q11EdgeS002G035082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G035082F02AtanP6 = N3.frac (4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_394ee6e7485b81d7
  have hBridge2 : q11EdgeS002G035082F02AtanP5 = N3.frac (35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2844a4336c303ed
  have hBridge3 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11352321037 : Int) * (11352321037 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (128875192927112755369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082F02AtanDown ^ 2) = (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanDown) := pow_two q11EdgeS002G035082F02AtanDown
  have hBridge10 : (q11EdgeS002G035082F02AtanDown ^ 2) = N3.frac (128875192927112755369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35550576040242965232892790108441892614693626403658752133970358511419880504219792040311083226854587849 : Int) * (128875192927112755369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082F02AtanP5 * (q11EdgeS002G035082F02AtanDown ^ 2)) = N3.frac (4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082F02AtanP5 * (q11EdgeS002G035082F02AtanDown ^ 2)) = q11EdgeS002G035082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082F02AtanDown ^ 2) 5 q11EdgeS002G035082F02AtanP5 q11EdgeS002G035082F02AtanP6 q11EdgeS002G035082F02AtanP5_exact hBridge19
def q11EdgeS002G035082F02AtanSeries : QI := ⟨((95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Rat) / (45045 * 2 ^ 494)), ((95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G035082F02AtanShifted : QI := ⟨((95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Rat) / (45045 * 2 ^ 494)), ((95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G035082F02AtanPositive : QI := ⟨((67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063 : Rat) / (859165191650390625 * 2 ^ 494)), ((67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G035082F02AtanValue : QI := ⟨((1681725333073 : Rat) / 1099511627776), ((1681725333075 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e4803299f423e183 : q11EdgeS002G035082F02AtanSeries.lo = N3.frac (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e77e202a0e120cba : q11EdgeS002G035082F02AtanSeries.hi = N3.frac (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanSeries_exact : atser q11EdgeS002G035082F02AtanRatio = q11EdgeS002G035082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082F02AtanRatio q11EdgeS002G035082F02AtanDown q11EdgeS002G035082F02AtanUp q11EdgeS002G035082F02AtanH0 q11EdgeS002G035082F02AtanP6 q11EdgeS002G035082F02AtanSeries
    q11EdgeS002G035082F02AtanDown_exact q11EdgeS002G035082F02AtanUp_exact q11EdgeS002G035082F02AtanH0_exact q11EdgeS002G035082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F02AtanDown = N3.frac (11352321037) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G035082F02AtanUp = N3.frac (45409284149) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082F02AtanH0 = N3.frac (8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a1a0e3ed768a53c
  have hBridge7 : q11EdgeS002G035082F02AtanP6 = N3.frac (4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_394ee6e7485b81d7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11352321037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11352321037 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11352321037 : Int) * (8528150493256159901410609066133019585372608704914779104259347312495295925047644623700286529378988866520302694168705453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (96814302251293830678619503276444802479358483284373372117491404799529760893458751288932711550396813855187217262619172141148514761 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanH0) = N3.frac (96814302251293830678619503276444802479358483284373372117491404799529760893458751288932711550396813855187217262619172141148514761) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11352321037 : Int) * (4581587345856304378663191965927255159573774493385611014604595589205538997893629176147099020665847255478978643785256911281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (52011650409217518976973368092365365959696152134755489274194664744215450482711745184651690818826995545802722769117101344384938918397 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanP6) = N3.frac (52011650409217518976973368092365365959696152134755489274194664744215450482711745184651690818826995545802722769117101344384938918397) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (52011650409217518976973368092365365959696152134755489274194664744215450482711745184651690818826995545802722769117101344384938918397 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (52011650409217518976973368092365365959696152134755489274194664744215450482711745184651690818826995545802722769117101344384938918397 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanP6) / (13 : Rat)) = N3.frac (52011650409217518976973368092365365959696152134755489274194664744215450482711745184651690818826995545802722769117101344384938918397) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((96814302251293830678619503276444802479358483284373372117491404799529760893458751288932711550396813855187217262619172141148514761 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (52011650409217518976973368092365365959696152134755489274194664744215450482711745184651690818826995545802722769117101344384938918397 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanH0) - ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanP6) / (13 : Rat))) = N3.frac (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((96814302251293830678619503276444802479358483284373372117491404799529760893458751288932711550396813855187217262619172141148514761 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (52011650409217518976973368092365365959696152134755489274194664744215450482711745184651690818826995545802722769117101344384938918397 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (95096064130895614293872704291989358962376764273922792632990260171767702628907963389204777602892418217288595996499108936718711828753901123904007268510053 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanH0) + ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanP6) / (13 : Rat))) = N3.frac (95096064130895614293872704291989358962376764273922792632990260171767702628907963389204777602892418217288595996499108936718711828753901123904007268510053) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45409284149 : Int) * 274877906944 - (11352321037 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G035082F02AtanUp - q11EdgeS002G035082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((95096064130895614293872704291989358962376764273922792632990260171767702628907963389204777602892418217288595996499108936718711828753901123904007268510053 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanH0) + ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F02AtanUp - q11EdgeS002G035082F02AtanDown)) = N3.frac (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082F02AtanSeries.lo = N3.frac (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4803299f423e183
  have hBridge52 : q11EdgeS002G035082F02AtanSeries.hi = N3.frac (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e77e202a0e120cba
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanH0) - ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanP6) / (13 : Rat))) = q11EdgeS002G035082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanH0) + ((q11EdgeS002G035082F02AtanDown * q11EdgeS002G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G035082F02AtanUp - q11EdgeS002G035082F02AtanDown)) = q11EdgeS002G035082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85915b2b5ad46241 : q11EdgeS002G035082F02AtanShifted.lo = N3.frac (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e78fb1167e3467cd : q11EdgeS002G035082F02AtanShifted.hi = N3.frac (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanShifted_exact : atanS q11EdgeS002G035082F02AtanReduced = q11EdgeS002G035082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082F02AtanReduced q11EdgeS002G035082F02AtanRatio q11EdgeS002G035082F02AtanIndex q11EdgeS002G035082F02AtanSeries q11EdgeS002G035082F02AtanShifted
    q11EdgeS002G035082F02AtanIndex_exact q11EdgeS002G035082F02AtanRatio_exact q11EdgeS002G035082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F02AtanSeries.lo = N3.frac (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e4803299f423e183
  have hBridge5 : q11EdgeS002G035082F02AtanSeries.hi = N3.frac (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e77e202a0e120cba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082F02AtanSeries.lo) = N3.frac (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082F02AtanSeries.hi) = N3.frac (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082F02AtanShifted.lo = N3.frac (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85915b2b5ad46241
  have hBridge17 : q11EdgeS002G035082F02AtanShifted.hi = N3.frac (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e78fb1167e3467cd
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082F02AtanSeries.lo) = q11EdgeS002G035082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082F02AtanSeries.hi) = q11EdgeS002G035082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_821eaa0fcf042f2b : q11EdgeS002G035082F02AtanPositive.lo = N3.frac (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_447377973fcbec89 : q11EdgeS002G035082F02AtanPositive.hi = N3.frac (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082F02AtanPositive_exact : atanP q11EdgeS002G035082F02AtanMagnitude = q11EdgeS002G035082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082F02AtanMagnitude q11EdgeS002G035082F02AtanReduced q11EdgeS002G035082F02AtanShifted q11EdgeS002G035082F02AtanPositive
    q11EdgeS002G035082F02AtanReduced_exact q11EdgeS002G035082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F02AtanMagnitude = N3.frac (24624687473253632775301) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (1 : Int) * 1016987362650000000000 < (24624687473253632775301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23607700110603632775300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082F02AtanShifted.lo = N3.frac (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85915b2b5ad46241
  have hBridge24 : q11EdgeS002G035082F02AtanShifted.hi = N3.frac (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e78fb1167e3467cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (95096064132991003115370023484616193581660934785920218238888515661392005094321844780121130208091027873570290704382919995006984467794929356247107887999333 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F02AtanShifted.hi) = N3.frac (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (95096064130895613933431966956111952451951323393830806532295925877912161958738936711791705757700024087652378622028029804305843038772388807316380564018843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F02AtanShifted.lo) = N3.frac (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082F02AtanPositive.lo = N3.frac (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_821eaa0fcf042f2b
  have hBridge46 : q11EdgeS002G035082F02AtanPositive.hi = N3.frac (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_447377973fcbec89
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082F02AtanShifted.hi) = q11EdgeS002G035082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082F02AtanShifted.lo) = q11EdgeS002G035082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082F02AtanValue_exact : atanI q11EdgeS002G035082F02AtanArgument = q11EdgeS002G035082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082F02AtanArgument q11EdgeS002G035082F02AtanMagnitude q11EdgeS002G035082F02AtanPositive q11EdgeS002G035082F02AtanValue
    q11EdgeS002G035082F02AtanMagnitude_exact q11EdgeS002G035082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F02AtanArgument = N3.frac (24624687473253632775301) (1016987362650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1016987362650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016987362649999999999 rfl
  have hInt7 : (0 : Int) * 1016987362650000000000 ≤ (24624687473253632775301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24624687473253632775301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082F02AtanPositive.lo = N3.frac (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_821eaa0fcf042f2b
  have hBridge10 : q11EdgeS002G035082F02AtanPositive.hi = N3.frac (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_447377973fcbec89
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681725333073 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30232132105219420056317060724396870455226737214026439149479375625638364421144258138221659394814716114857201300624860212172214017999520781079664864411384978296052645888 rfl
  have hInt13 : (67212456965474350780351759426486059480925806854075304154035138566612328057232623833465071661377265373157939211993820686466051682430042468092209939644990005920782446063 : Int) * 1099511627776 < ((1681725333073 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13711356472588039338240454030613497120537513828580943816286476013838157446085848848753086984089970085422299984488815202929490377148460722552160441188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G035082F02AtanPositive.lo) = N3.frac (1681725333073) 1099511627776 := root129_rdn_cert (1681725333073 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681725333075 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30232139905791435192122523446038994798566361089382898035190467780724640860024786894976026160379412612296192707722980319449404859846203427356818500906226466087675887615 rfl
  have hInt17 : (67212456965514317157485273418762155820442189005488780134877227906990004314094513319406164301276598811114013354394685864574023083909904297410202121822384156908179853841 : Int) * 1099511627776 ≤ (1681725333075 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13711348672016024202434991308971372777197889953224484930575383858751881007205320091998720218525273587983308577390695095652299535301778076275006804693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G035082F02AtanPositive.hi) = N3.frac (1681725333075) 1099511627776 := root129_rup_cert (1681725333075 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082F02AtanValue.lo = N3.frac (1681725333073) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G035082F02AtanValue.hi = N3.frac (1681725333075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681725333073 : Int) * 1099511627776 = (1681725333073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082F02AtanPositive.lo) = q11EdgeS002G035082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681725333075 : Int) * 1099511627776 = (1681725333075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082F02AtanPositive.hi) = q11EdgeS002G035082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082F02 : EV := ⟨⟨((1747382048579 : Rat) / 549755813888), ((218422756081 : Rat) / 68719476736)⟩, ⟨((1745261040231 : Rat) / 1099511627776), ((1745261040259 : Rat) / 1099511627776)⟩, ⟨((1681725333073 : Rat) / 1099511627776), ((1681725333075 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G035082F02AtU_exact : edge q11EdgeS002G035082F02U q11EdgeS002G035082Y = q11EdgeS002G035082F02 := by
  refine q11Edge082_exact q11EdgeS002G035082F02U q11EdgeS002G035082Y q11EdgeS002G035082F02LogArgument q11EdgeS002G035082F02AtanArgument q11EdgeS002G035082F02LogValue q11EdgeS002G035082F02AtanValue q11EdgeS002G035082F02
    q11EdgeS002G035082F02LogArgument_exact q11EdgeS002G035082F02AtanArgument_exact q11EdgeS002G035082F02LogValue_exact q11EdgeS002G035082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082F02U = N3.frac (24624687473253632775301) (5039444834987502245000) := rfl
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
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (24624687473253632775301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24624687473253632775301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082F02LogValue.lo = N3.frac (1745261040231) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G035082F02LogValue.hi = N3.frac (1745261040259) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1745261040231 : Int) * (1099511627776 : Int) = (1745261040231 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.lo) = N3.frac (1745261040231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1745261040259 : Int) * (1099511627776 : Int) = (1745261040259 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.hi) = N3.frac (1745261040259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082F02AtanValue.lo = N3.frac (1681725333073) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G035082F02AtanValue.hi = N3.frac (1681725333075) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1745261040231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645749412455 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.lo) - (1 : Rat)) = N3.frac (645749412455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24624687473253632775301 : Int) * (645749412455 : Int) * (1108185638720892862003280871424000 : Int) = (3180275493548306378368990357154791 : Int) * 5039444834987502245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.lo) - (1 : Rat))) = N3.frac (3180275493548306378368990357154791) (1108185638720892862003280871424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (1681725333073 : Int) * (8657700302506975484400631808 : Int) = (2672333454974379828005390625 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082F02AtanValue.lo) = N3.frac (2672333454974379828005390625) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3180275493548306378368990357154791 : Int) * 8657700302506975484400631808 + (2672333454974379828005390625 : Int) * 1108185638720892862003280871424000) * (1108185638720892862003280871424000 : Int) = (3522334175785026996353680357154791 : Int) * 1108185638720892862003280871424000 * 8657700302506975484400631808 := rfl
  have hBridge57 : ((q11EdgeS002G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F02AtanValue.lo)) = N3.frac (3522334175785026996353680357154791) (1108185638720892862003280871424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1745261040259 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645749412483 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.hi) - (1 : Rat)) = N3.frac (645749412483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24624687473253632775301 : Int) * (645749412483 : Int) * (5540928193604464310016404357120000 : Int) = (15901377468431023141096053503482383 : Int) * 5039444834987502245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.hi) - (1 : Rat))) = N3.frac (15901377468431023141096053503482383) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (1681725333075 : Int) * (8657700302506975484400631808 : Int) = (2672333454977557913513671875 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082F02AtanValue.hi) = N3.frac (2672333454977557913513671875) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15901377468431023141096053503482383 : Int) * 8657700302506975484400631808 + (2672333454977557913513671875 : Int) * 5540928193604464310016404357120000) * (5540928193604464310016404357120000 : Int) = (17611670879616660205744803503482383 : Int) * 5540928193604464310016404357120000 * 8657700302506975484400631808 := rfl
  have hBridge77 : ((q11EdgeS002G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F02AtanValue.hi)) = N3.frac (17611670879616660205744803503482383) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1108185638720892862003280871424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3494764097158 : Int) * 1108185638720892862003280871424000 ≤ (3522334175785026996353680357154791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547646578396548247674458594082816 rfl
  have hInt80 : (3522334175785026996353680357154791 : Int) * 1099511627776 < ((3494764097158 : Int)+1) * 1108185638720892862003280871424000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560539060324344614328822277341183 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F02AtanValue.lo))) = N3.frac (3494764097158) 1099511627776 := root129_rdn_cert (3494764097158 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5540928193604464310016404357120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3494764097296 : Int)-1) * 5540928193604464310016404357120000 < (17611670879616660205744803503482383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3971095030627566815001010879070207 rfl
  have hInt84 : (17611670879616660205744803503482383 : Int) * 1099511627776 ≤ (3494764097296 : Int) * 5540928193604464310016404357120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1569833162976897495015393478049792 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F02AtanValue.hi))) = N3.frac (3494764097296) 1099511627776 := root129_rup_cert (3494764097296 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082F02.g.lo = N3.frac (1747382048579) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3494764097158 : Int) * 549755813888 = (1747382048579 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F02AtanValue.lo))) = q11EdgeS002G035082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082F02.g.hi = N3.frac (218422756081) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3494764097296 : Int) * 68719476736 = (218422756081 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082F02AtanValue.hi))) = q11EdgeS002G035082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082F02.l.lo = N3.frac (1745261040231) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1745261040231 : Int) * 1099511627776 = (1745261040231 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.lo) = q11EdgeS002G035082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082F02.l.hi = N3.frac (1745261040259) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1745261040259 : Int) * 1099511627776 = (1745261040259 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082F02LogValue.hi) = q11EdgeS002G035082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082F02.a.lo = N3.frac (1681725333073) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681725333073 : Int) * 1099511627776 = (1681725333073 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G035082F02AtanValue.lo = q11EdgeS002G035082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082F02.a.hi = N3.frac (1681725333075) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681725333075 : Int) * 1099511627776 = (1681725333075 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G035082F02AtanValue.hi = q11EdgeS002G035082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082F02_exact : edge (q11EdgeS002G035082X + frequencyEdge 2) q11EdgeS002G035082Y = q11EdgeS002G035082F02 := by
  rw [q11EdgeS002G035082F02U_exact]
  exact q11EdgeS002G035082F02AtU_exact

end Li2Lean.P0.Q11Data
end
