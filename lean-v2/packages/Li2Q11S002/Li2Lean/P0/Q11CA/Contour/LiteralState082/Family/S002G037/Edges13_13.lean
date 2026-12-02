/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082F04U : Rat := ((34709603231071320366949 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082F04LogArgument : Rat := ((1205827144880923093437285818619179740011568601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082F04AtanArgument : Rat := ((34709603231071320366949 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082F04U_exact : q11EdgeS002G037082X + frequencyEdge 4 = q11EdgeS002G037082F04U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 2 + (9 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (34709603231071320366949 : Int) * 5040830206232774005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G037082X + frequencyEdge 4) = N3.frac (34709603231071320366949) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082F04U = N3.frac (34709603231071320366949) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34709603231071320366949 : Int) * 5040830206232774005000 = (34709603231071320366949 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X + frequencyEdge 4) = q11EdgeS002G037082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082F04LogArgument_exact : q11EdgeS002G037082F04U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082F04LogArgument := by
  have hBridge1 : q11EdgeS002G037082F04U = N3.frac (34709603231071320366949) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34709603231071320366949 : Int) * (34709603231071320366949 : Int) * (25409969168068750907205373797403740025000000 : Int) = (1204756556458396642639183318619179740011568601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082F04U * q11EdgeS002G037082F04U) = N3.frac (1204756556458396642639183318619179740011568601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04U ^ 2) = (q11EdgeS002G037082F04U * q11EdgeS002G037082F04U) := pow_two q11EdgeS002G037082F04U
  have hBridge8 : (q11EdgeS002G037082F04U ^ 2) = N3.frac (1204756556458396642639183318619179740011568601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1204756556458396642639183318619179740011568601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (1205827144880923093437285818619179740011568601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082F04U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (1205827144880923093437285818619179740011568601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082F04LogArgument = N3.frac (1205827144880923093437285818619179740011568601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1205827144880923093437285818619179740011568601 : Int) * 25409969168068750907205373797403740025000000 = (1205827144880923093437285818619179740011568601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082F04U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082F04AtanArgument_exact : q11EdgeS002G037082F04U / q11EdgeS002G037082Y = q11EdgeS002G037082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G037082F04U = N3.frac (34709603231071320366949) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34709603231071320366949 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (34709603231071320366949 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082F04U / q11EdgeS002G037082Y) = N3.frac (34709603231071320366949) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082F04AtanArgument = N3.frac (34709603231071320366949) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34709603231071320366949 : Int) * 1034692428950000000000 = (34709603231071320366949 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082F04U / q11EdgeS002G037082Y) = q11EdgeS002G037082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082F04LogK : Int := 6
def q11EdgeS002G037082F04LogDown : Rat := ((815268703025 : Rat) / 1099511627776)
def q11EdgeS002G037082F04LogUp : Rat := ((407634351513 : Rat) / 549755813888)
def q11EdgeS002G037082F04LogY : Rat := ((-284242924751 : Rat) / 1914780330801)
theorem q11EdgeS002G037082F04LogK_exact : logRed q11EdgeS002G037082F04LogArgument = q11EdgeS002G037082F04LogK := by
  have hBridge1 : q11EdgeS002G037082F04LogArgument = N3.frac (1205827144880923093437285818619179740011568601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5690290841372047554954109514544832488391401 : Int) * 1205827144880923093437285818619179740011568601 + (-270032093050163310760537175914576395126767090 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082F04LogArgument.num = (1205827144880923093437285818619179740011568601 : Int) ∧ q11EdgeS002G037082F04LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (5690290841372047554954109514544832488391401) (-270032093050163310760537175914576395126767090) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1205827144880923093437285818619179740011568601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1205827144880923093437285818619179740011568601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1205827144880923093437285818619179740011568601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (813119013378200029030571961516919680800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1205827144880923093437285818619179740011568601 : Int) * 1 * (813119013378200029030571961516919680800000000 : Int) = (1205827144880923093437285818619179740011568601 : Int) * 25409969168068750907205373797403740025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082F04LogArgument / pow2z (5 : Int)) = N3.frac (1205827144880923093437285818619179740011568601) (813119013378200029030571961516919680800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (813119013378200029030571961516919680800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813119013378200029030571961516919680799999999 rfl
  have hInt41 : (4 : Int) * 813119013378200029030571961516919680800000000 < (1205827144880923093437285818619179740011568601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365005381129969164189569609789860496834705802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G037082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G037082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1205827144880923093437285818619179740011568601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G037082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G037082F04LogDown_exact : rdn (q11EdgeS002G037082F04LogArgument / pow2z q11EdgeS002G037082F04LogK) = q11EdgeS002G037082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogArgument = N3.frac (1205827144880923093437285818619179740011568601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1626238026756400058061143923033839361600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1205827144880923093437285818619179740011568601 : Int) * 1 * (1626238026756400058061143923033839361600000000 : Int) = (1205827144880923093437285818619179740011568601 : Int) * 25409969168068750907205373797403740025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F04LogArgument / pow2z q11EdgeS002G037082F04LogK) = N3.frac (1205827144880923093437285818619179740011568601) (1626238026756400058061143923033839361600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1626238026756400058061143923033839361600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815268703025 : Int) * 1626238026756400058061143923033839361600000000 ≤ (1205827144880923093437285818619179740011568601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 884813201155971121676365076214280716601061376 rfl
  have hInt18 : (1205827144880923093437285818619179740011568601 : Int) * 1099511627776 < ((815268703025 : Int)+1) * 1626238026756400058061143923033839361600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741424825600428936384778846819558644998938623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082F04LogArgument / pow2z q11EdgeS002G037082F04LogK)) = N3.frac (815268703025) 1099511627776 := root129_rdn_cert (815268703025 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F04LogDown = N3.frac (815268703025) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815268703025 : Int) * 1099511627776 = (815268703025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082F04LogArgument / pow2z q11EdgeS002G037082F04LogK)) = q11EdgeS002G037082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F04LogUp_exact : rup (q11EdgeS002G037082F04LogArgument / pow2z q11EdgeS002G037082F04LogK) = q11EdgeS002G037082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogArgument = N3.frac (1205827144880923093437285818619179740011568601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1626238026756400058061143923033839361600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1205827144880923093437285818619179740011568601 : Int) * 1 * (1626238026756400058061143923033839361600000000 : Int) = (1205827144880923093437285818619179740011568601 : Int) * 25409969168068750907205373797403740025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F04LogArgument / pow2z q11EdgeS002G037082F04LogK) = N3.frac (1205827144880923093437285818619179740011568601) (1626238026756400058061143923033839361600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1626238026756400058061143923033839361600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815268703026 : Int)-1) * 1626238026756400058061143923033839361600000000 < (1205827144880923093437285818619179740011568601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884813201155971121676365076214280716601061375 rfl
  have hInt18 : (1205827144880923093437285818619179740011568601 : Int) * 1099511627776 ≤ (815268703026 : Int) * 1626238026756400058061143923033839361600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741424825600428936384778846819558644998938624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082F04LogArgument / pow2z q11EdgeS002G037082F04LogK)) = N3.frac (815268703026) 1099511627776 := root129_rup_cert (815268703026 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F04LogUp = N3.frac (407634351513) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815268703026 : Int) * 549755813888 = (407634351513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082F04LogArgument / pow2z q11EdgeS002G037082F04LogK)) = q11EdgeS002G037082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F04LogY_exact : logCoordinate q11EdgeS002G037082F04LogDown = q11EdgeS002G037082F04LogY := by
  have hBridge1 : q11EdgeS002G037082F04LogDown = N3.frac (815268703025) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815268703025 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284242924751 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082F04LogDown - (1 : Rat)) = N3.frac (-284242924751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815268703025 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914780330801 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082F04LogDown + (1 : Rat)) = N3.frac (1914780330801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284242924751 : Int) * 1099511627776 * (1914780330801 : Int) = (-284242924751 : Int) * 1099511627776 * (1914780330801 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082F04LogDown - (1 : Rat)) / (q11EdgeS002G037082F04LogDown + (1 : Rat))) = N3.frac (-284242924751) (1914780330801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082F04LogDown = ((q11EdgeS002G037082F04LogDown - (1 : Rat)) / (q11EdgeS002G037082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082F04LogDown = N3.frac (-284242924751) (1914780330801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt23 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284242924751 : Int) * 1914780330801 = (-284242924751 : Int) * 1914780330801 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082F04LogDown = q11EdgeS002G037082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082F04LogH0 : Rat := ((256963410486599368720196829344157616407468872825399079165243693956107654369674294584907716486785521167764131358835493509475212 : Rat) / 255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385)
def q11EdgeS002G037082F04LogH1 : Rat := ((23501005251000646300922779935120414831134479655005855506028004988889329853812279117545112131371170827 : Rat) / 69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385)
def q11EdgeS002G037082F04LogH2 : Rat := ((3855711871930395491982866869831071309259525050040828737134155541321278632032 : Rat) / 18974680648781965982008766736052266739646403305555366795716149889195360148385)
def q11EdgeS002G037082F04LogH3 : Rat := ((150446102138588031906845360982810147623998623268471 : Rat) / 1035062455138089323873311555915286650617490069566477)
def q11EdgeS002G037082F04LogH4 : Rat := ((4561929692209475635336180 : Rat) / 40330220867446256882317611)
def q11EdgeS002G037082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F04LogP1 : Rat := ((80794040271002648412001 : Rat) / 3666383715222386989301601)
def q11EdgeS002G037082F04LogP2 : Rat := ((6527676943312397705252725994398628127040824001 : Rat) / 13442369547247913297055994232666060397629741163201)
def q11EdgeS002G037082F04LogP3 : Rat := ((527397393834077332309712051774745957503551168383326935341901177236001 : Rat) / 49284884802031080472750043470265627895185463131312641027834155556351584801)
def q11EdgeS002G037082F04LogP4 : Rat := ((42610566276252287844346251249312513017783142294414197019887040842131639307112218853057648001 : Rat) / 180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401)
def q11EdgeS002G037082F04LogP5 : Rat := ((3442679807693754705387090235545269910854790978182299737979349782904857666936701825310067803402400824601510682060001 : Rat) / 662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001)
def q11EdgeS002G037082F04LogP6 : Rat := ((278148011022976870936758605646249910210296850334158899438291299058202021369462214451707137191855592830054716200768484969233368402050472001 : Rat) / 2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601)
theorem q11EdgeS002G037082F04LogH6_exact : hsum (q11EdgeS002G037082F04LogY ^ 2) 6 0 = q11EdgeS002G037082F04LogH6 := by
  have hBridge1 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt2 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge6 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge8 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082F04LogH5_exact : hsum (q11EdgeS002G037082F04LogY ^ 2) 5 1 = q11EdgeS002G037082F04LogH5 := by
  have hBridge1 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt2 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge6 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge8 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80794040271002648412001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3666383715222386989301601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH6)) = q11EdgeS002G037082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 5 0 q11EdgeS002G037082F04LogH6 q11EdgeS002G037082F04LogH5 q11EdgeS002G037082F04LogH6_exact hBridge32
theorem q11EdgeS002G037082F04LogH4_exact : hsum (q11EdgeS002G037082F04LogY ^ 2) 4 2 = q11EdgeS002G037082F04LogH4 := by
  have hBridge1 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt2 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge6 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge8 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogH4 = N3.frac (4561929692209475635336180) (40330220867446256882317611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40330220867446256882317611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80794040271002648412001 : Int) * (1 : Int) * (40330220867446256882317611 : Int) = (80794040271002648412001 : Int) * 3666383715222386989301601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH5) = N3.frac (80794040271002648412001) (40330220867446256882317611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40330220867446256882317611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40330220867446256882317611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40330220867446256882317611 + (80794040271002648412001 : Int) * 9) * (40330220867446256882317611 : Int) = (4561929692209475635336180 : Int) * 9 * 40330220867446256882317611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH5)) = N3.frac (4561929692209475635336180) (40330220867446256882317611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40330220867446256882317611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40330220867446256882317611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4561929692209475635336180 : Int) * 40330220867446256882317611 = (4561929692209475635336180 : Int) * 40330220867446256882317611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH5)) = q11EdgeS002G037082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 4 1 q11EdgeS002G037082F04LogH5 q11EdgeS002G037082F04LogH4 q11EdgeS002G037082F04LogH5_exact hBridge32
theorem q11EdgeS002G037082F04LogH3_exact : hsum (q11EdgeS002G037082F04LogY ^ 2) 3 3 = q11EdgeS002G037082F04LogH3 := by
  have hBridge1 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt2 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge6 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge8 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogH3 = N3.frac (150446102138588031906845360982810147623998623268471) (1035062455138089323873311555915286650617490069566477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F04LogH4 = N3.frac (4561929692209475635336180) (40330220867446256882317611) := rfl
  have hInt19 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40330220867446256882317611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147866065019727046267615936559326664373927152795211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80794040271002648412001 : Int) * (4561929692209475635336180 : Int) * (147866065019727046267615936559326664373927152795211 : Int) = (368576731265855091318489203354783321438781496180 : Int) * 3666383715222386989301601 * 40330220867446256882317611 := rfl
  have hBridge23 : ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH4) = N3.frac (368576731265855091318489203354783321438781496180) (147866065019727046267615936559326664373927152795211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147866065019727046267615936559326664373927152795211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1035062455138089323873311555915286650617490069566477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147866065019727046267615936559326664373927152795211 + (368576731265855091318489203354783321438781496180 : Int) * 7) * (1035062455138089323873311555915286650617490069566477 : Int) = (150446102138588031906845360982810147623998623268471 : Int) * 7 * 147866065019727046267615936559326664373927152795211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH4)) = N3.frac (150446102138588031906845360982810147623998623268471) (1035062455138089323873311555915286650617490069566477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1035062455138089323873311555915286650617490069566477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1035062455138089323873311555915286650617490069566477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150446102138588031906845360982810147623998623268471 : Int) * 1035062455138089323873311555915286650617490069566477 = (150446102138588031906845360982810147623998623268471 : Int) * 1035062455138089323873311555915286650617490069566477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH4)) = q11EdgeS002G037082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 3 2 q11EdgeS002G037082F04LogH4 q11EdgeS002G037082F04LogH3 q11EdgeS002G037082F04LogH4_exact hBridge32
theorem q11EdgeS002G037082F04LogH2_exact : hsum (q11EdgeS002G037082F04LogY ^ 2) 2 4 = q11EdgeS002G037082F04LogH2 := by
  have hBridge1 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt2 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge6 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge8 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogH2 = N3.frac (3855711871930395491982866869831071309259525050040828737134155541321278632032) (18974680648781965982008766736052266739646403305555366795716149889195360148385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F04LogH3 = N3.frac (150446102138588031906845360982810147623998623268471) (1035062455138089323873311555915286650617490069566477) := rfl
  have hInt19 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1035062455138089323873311555915286650617490069566477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3794936129756393196401753347210453347929280661111073359143229977839072029677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80794040271002648412001 : Int) * (150446102138588031906845360982810147623998623268471 : Int) * (3794936129756393196401753347210453347929280661111073359143229977839072029677 : Int) = (12155148434800459116222704524123592266048877785951075598185112696441320471 : Int) * 3666383715222386989301601 * 1035062455138089323873311555915286650617490069566477 := rfl
  have hBridge23 : ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH3) = N3.frac (12155148434800459116222704524123592266048877785951075598185112696441320471) (3794936129756393196401753347210453347929280661111073359143229977839072029677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3794936129756393196401753347210453347929280661111073359143229977839072029677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18974680648781965982008766736052266739646403305555366795716149889195360148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3794936129756393196401753347210453347929280661111073359143229977839072029677 + (12155148434800459116222704524123592266048877785951075598185112696441320471 : Int) * 5) * (18974680648781965982008766736052266739646403305555366795716149889195360148385 : Int) = (3855711871930395491982866869831071309259525050040828737134155541321278632032 : Int) * 5 * 3794936129756393196401753347210453347929280661111073359143229977839072029677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH3)) = N3.frac (3855711871930395491982866869831071309259525050040828737134155541321278632032) (18974680648781965982008766736052266739646403305555366795716149889195360148385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18974680648781965982008766736052266739646403305555366795716149889195360148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18974680648781965982008766736052266739646403305555366795716149889195360148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3855711871930395491982866869831071309259525050040828737134155541321278632032 : Int) * 18974680648781965982008766736052266739646403305555366795716149889195360148385 = (3855711871930395491982866869831071309259525050040828737134155541321278632032 : Int) * 18974680648781965982008766736052266739646403305555366795716149889195360148385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH3)) = q11EdgeS002G037082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 2 3 q11EdgeS002G037082F04LogH3 q11EdgeS002G037082F04LogH2 q11EdgeS002G037082F04LogH3_exact hBridge32
theorem q11EdgeS002G037082F04LogH1_exact : hsum (q11EdgeS002G037082F04LogY ^ 2) 1 5 = q11EdgeS002G037082F04LogH1 := by
  have hBridge1 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt2 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge6 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge8 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogH1 = N3.frac (23501005251000646300922779935120414831134479655005855506028004988889329853812279117545112131371170827) (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F04LogH2 = N3.frac (3855711871930395491982866869831071309259525050040828737134155541321278632032) (18974680648781965982008766736052266739646403305555366795716149889195360148385) := rfl
  have hInt19 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18974680648781965982008766736052266739646403305555366795716149889195360148385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80794040271002648412001 : Int) * (3855711871930395491982866869831071309259525050040828737134155541321278632032 : Int) * (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 : Int) = (311518540254127379401814622157620934051291207997430136890797124191456602117487834486397738411816032 : Int) * 3666383715222386989301601 * 18974680648781965982008766736052266739646403305555366795716149889195360148385 := rfl
  have hBridge23 : ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH2) = N3.frac (311518540254127379401814622157620934051291207997430136890797124191456602117487834486397738411816032) (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 + (311518540254127379401814622157620934051291207997430136890797124191456602117487834486397738411816032 : Int) * 3) * (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 : Int) = (23501005251000646300922779935120414831134479655005855506028004988889329853812279117545112131371170827 : Int) * 3 * 69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH2)) = N3.frac (23501005251000646300922779935120414831134479655005855506028004988889329853812279117545112131371170827) (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23501005251000646300922779935120414831134479655005855506028004988889329853812279117545112131371170827 : Int) * 69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 = (23501005251000646300922779935120414831134479655005855506028004988889329853812279117545112131371170827 : Int) * 69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH2)) = q11EdgeS002G037082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 1 4 q11EdgeS002G037082F04LogH2 q11EdgeS002G037082F04LogH1 q11EdgeS002G037082F04LogH2_exact hBridge32
theorem q11EdgeS002G037082F04LogH0_exact : hsum (q11EdgeS002G037082F04LogY ^ 2) 0 6 = q11EdgeS002G037082F04LogH0 := by
  have hBridge1 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt2 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge6 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge8 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F04LogH0 = N3.frac (256963410486599368720196829344157616407468872825399079165243693956107654369674294584907716486785521167764131358835493509475212) (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F04LogH1 = N3.frac (23501005251000646300922779935120414831134479655005855506028004988889329853812279117545112131371170827) (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385) := rfl
  have hInt19 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80794040271002648412001 : Int) * (23501005251000646300922779935120414831134479655005855506028004988889329853812279117545112131371170827 : Int) * (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 : Int) = (1898741164658390920628124580668311683248659268771192151439196926173560860267366484270077816216829086409685988214403647894827 : Int) * 3666383715222386989301601 * 69568460132239556764562895938888381691249565341025276107411623594093619755084373849176143178878064385 := rfl
  have hBridge23 : ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH1) = N3.frac (1898741164658390920628124580668311683248659268771192151439196926173560860267366484270077816216829086409685988214403647894827) (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 + (1898741164658390920628124580668311683248659268771192151439196926173560860267366484270077816216829086409685988214403647894827 : Int) * 1) * (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 : Int) = (256963410486599368720196829344157616407468872825399079165243693956107654369674294584907716486785521167764131358835493509475212 : Int) * 1 * 255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH1)) = N3.frac (256963410486599368720196829344157616407468872825399079165243693956107654369674294584907716486785521167764131358835493509475212) (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (256963410486599368720196829344157616407468872825399079165243693956107654369674294584907716486785521167764131358835493509475212 : Int) * 255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 = (256963410486599368720196829344157616407468872825399079165243693956107654369674294584907716486785521167764131358835493509475212 : Int) * 255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F04LogY ^ 2) * q11EdgeS002G037082F04LogH1)) = q11EdgeS002G037082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 0 5 q11EdgeS002G037082F04LogH1 q11EdgeS002G037082F04LogH0 q11EdgeS002G037082F04LogH1_exact hBridge32
theorem q11EdgeS002G037082F04LogP0_exact : (q11EdgeS002G037082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F04LogP0 := by
  have hBridge1 : q11EdgeS002G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082F04LogP1_exact : (q11EdgeS002G037082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F04LogP1 := by
  have hBridge1 : q11EdgeS002G037082F04LogP1 = N3.frac (80794040271002648412001) (3666383715222386989301601) := rfl
  have hBridge2 : q11EdgeS002G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt4 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge8 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge10 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80794040271002648412001 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1 * 3666383715222386989301601 := rfl
  have hBridge15 : (q11EdgeS002G037082F04LogP0 * (q11EdgeS002G037082F04LogY ^ 2)) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80794040271002648412001 : Int) * 3666383715222386989301601 = (80794040271002648412001 : Int) * 3666383715222386989301601 := rfl
  have hBridge19 : (q11EdgeS002G037082F04LogP0 * (q11EdgeS002G037082F04LogY ^ 2)) = q11EdgeS002G037082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 0 q11EdgeS002G037082F04LogP0 q11EdgeS002G037082F04LogP1 q11EdgeS002G037082F04LogP0_exact hBridge19
theorem q11EdgeS002G037082F04LogP2_exact : (q11EdgeS002G037082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F04LogP2 := by
  have hBridge1 : q11EdgeS002G037082F04LogP2 = N3.frac (6527676943312397705252725994398628127040824001) (13442369547247913297055994232666060397629741163201) := rfl
  have hBridge2 : q11EdgeS002G037082F04LogP1 = N3.frac (80794040271002648412001) (3666383715222386989301601) := rfl
  have hBridge3 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt4 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge8 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge10 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge9.trans hBridge8
  have hInt11 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13442369547247913297055994232666060397629741163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80794040271002648412001 : Int) * (80794040271002648412001 : Int) * (13442369547247913297055994232666060397629741163201 : Int) = (6527676943312397705252725994398628127040824001 : Int) * 3666383715222386989301601 * 3666383715222386989301601 := rfl
  have hBridge15 : (q11EdgeS002G037082F04LogP1 * (q11EdgeS002G037082F04LogY ^ 2)) = N3.frac (6527676943312397705252725994398628127040824001) (13442369547247913297055994232666060397629741163201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13442369547247913297055994232666060397629741163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13442369547247913297055994232666060397629741163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6527676943312397705252725994398628127040824001 : Int) * 13442369547247913297055994232666060397629741163201 = (6527676943312397705252725994398628127040824001 : Int) * 13442369547247913297055994232666060397629741163201 := rfl
  have hBridge19 : (q11EdgeS002G037082F04LogP1 * (q11EdgeS002G037082F04LogY ^ 2)) = q11EdgeS002G037082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 1 q11EdgeS002G037082F04LogP1 q11EdgeS002G037082F04LogP2 q11EdgeS002G037082F04LogP1_exact hBridge19
theorem q11EdgeS002G037082F04LogP3_exact : (q11EdgeS002G037082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F04LogP3 := by
  have hBridge1 : q11EdgeS002G037082F04LogP3 = N3.frac (527397393834077332309712051774745957503551168383326935341901177236001) (49284884802031080472750043470265627895185463131312641027834155556351584801) := rfl
  have hBridge2 : q11EdgeS002G037082F04LogP2 = N3.frac (6527676943312397705252725994398628127040824001) (13442369547247913297055994232666060397629741163201) := rfl
  have hBridge3 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt4 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge8 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge10 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge9.trans hBridge8
  have hInt11 : (13442369547247913297055994232666060397629741163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49284884802031080472750043470265627895185463131312641027834155556351584801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6527676943312397705252725994398628127040824001 : Int) * (80794040271002648412001 : Int) * (49284884802031080472750043470265627895185463131312641027834155556351584801 : Int) = (527397393834077332309712051774745957503551168383326935341901177236001 : Int) * 13442369547247913297055994232666060397629741163201 * 3666383715222386989301601 := rfl
  have hBridge15 : (q11EdgeS002G037082F04LogP2 * (q11EdgeS002G037082F04LogY ^ 2)) = N3.frac (527397393834077332309712051774745957503551168383326935341901177236001) (49284884802031080472750043470265627895185463131312641027834155556351584801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49284884802031080472750043470265627895185463131312641027834155556351584801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49284884802031080472750043470265627895185463131312641027834155556351584801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527397393834077332309712051774745957503551168383326935341901177236001 : Int) * 49284884802031080472750043470265627895185463131312641027834155556351584801 = (527397393834077332309712051774745957503551168383326935341901177236001 : Int) * 49284884802031080472750043470265627895185463131312641027834155556351584801 := rfl
  have hBridge19 : (q11EdgeS002G037082F04LogP2 * (q11EdgeS002G037082F04LogY ^ 2)) = q11EdgeS002G037082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 2 q11EdgeS002G037082F04LogP2 q11EdgeS002G037082F04LogP3 q11EdgeS002G037082F04LogP2_exact hBridge19
theorem q11EdgeS002G037082F04LogP4_exact : (q11EdgeS002G037082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F04LogP4 := by
  have hBridge1 : q11EdgeS002G037082F04LogP4 = N3.frac (42610566276252287844346251249312513017783142294414197019887040842131639307112218853057648001) (180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401) := rfl
  have hBridge2 : q11EdgeS002G037082F04LogP3 = N3.frac (527397393834077332309712051774745957503551168383326935341901177236001) (49284884802031080472750043470265627895185463131312641027834155556351584801) := rfl
  have hBridge3 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt4 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge8 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge10 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge9.trans hBridge8
  have hInt11 : (49284884802031080472750043470265627895185463131312641027834155556351584801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (527397393834077332309712051774745957503551168383326935341901177236001 : Int) * (80794040271002648412001 : Int) * (180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401 : Int) = (42610566276252287844346251249312513017783142294414197019887040842131639307112218853057648001 : Int) * 49284884802031080472750043470265627895185463131312641027834155556351584801 * 3666383715222386989301601 := rfl
  have hBridge15 : (q11EdgeS002G037082F04LogP3 * (q11EdgeS002G037082F04LogY ^ 2)) = N3.frac (42610566276252287844346251249312513017783142294414197019887040842131639307112218853057648001) (180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42610566276252287844346251249312513017783142294414197019887040842131639307112218853057648001 : Int) * 180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401 = (42610566276252287844346251249312513017783142294414197019887040842131639307112218853057648001 : Int) * 180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401 := rfl
  have hBridge19 : (q11EdgeS002G037082F04LogP3 * (q11EdgeS002G037082F04LogY ^ 2)) = q11EdgeS002G037082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 3 q11EdgeS002G037082F04LogP3 q11EdgeS002G037082F04LogP4 q11EdgeS002G037082F04LogP3_exact hBridge19
theorem q11EdgeS002G037082F04LogP5_exact : (q11EdgeS002G037082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F04LogP5 := by
  have hBridge1 : q11EdgeS002G037082F04LogP5 = N3.frac (3442679807693754705387090235545269910854790978182299737979349782904857666936701825310067803402400824601510682060001) (662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001) := rfl
  have hBridge2 : q11EdgeS002G037082F04LogP4 = N3.frac (42610566276252287844346251249312513017783142294414197019887040842131639307112218853057648001) (180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401) := rfl
  have hBridge3 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt4 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge8 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge10 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge9.trans hBridge8
  have hInt11 : (180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42610566276252287844346251249312513017783142294414197019887040842131639307112218853057648001 : Int) * (80794040271002648412001 : Int) * (662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001 : Int) = (3442679807693754705387090235545269910854790978182299737979349782904857666936701825310067803402400824601510682060001 : Int) * 180697299044778069518345184256852939457791078807857860019250970374269142220998373634223748516566401 * 3666383715222386989301601 := rfl
  have hBridge15 : (q11EdgeS002G037082F04LogP4 * (q11EdgeS002G037082F04LogY ^ 2)) = N3.frac (3442679807693754705387090235545269910854790978182299737979349782904857666936701825310067803402400824601510682060001) (662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3442679807693754705387090235545269910854790978182299737979349782904857666936701825310067803402400824601510682060001 : Int) * 662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001 = (3442679807693754705387090235545269910854790978182299737979349782904857666936701825310067803402400824601510682060001 : Int) * 662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001 := rfl
  have hBridge19 : (q11EdgeS002G037082F04LogP4 * (q11EdgeS002G037082F04LogY ^ 2)) = q11EdgeS002G037082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 4 q11EdgeS002G037082F04LogP4 q11EdgeS002G037082F04LogP5 q11EdgeS002G037082F04LogP4_exact hBridge19
theorem q11EdgeS002G037082F04LogP6_exact : (q11EdgeS002G037082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F04LogP6 := by
  have hBridge1 : q11EdgeS002G037082F04LogP6 = N3.frac (278148011022976870936758605646249910210296850334158899438291299058202021369462214451707137191855592830054716200768484969233368402050472001) (2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601) := rfl
  have hBridge2 : q11EdgeS002G037082F04LogP5 = N3.frac (3442679807693754705387090235545269910854790978182299737979349782904857666936701825310067803402400824601510682060001) (662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001) := rfl
  have hBridge3 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hInt4 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge8 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge10 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge9.trans hBridge8
  have hInt11 : (662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3442679807693754705387090235545269910854790978182299737979349782904857666936701825310067803402400824601510682060001 : Int) * (80794040271002648412001 : Int) * (2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601 : Int) = (278148011022976870936758605646249910210296850334158899438291299058202021369462214451707137191855592830054716200768484969233368402050472001 : Int) * 662505634602444098180697934450621570712260294952280226009881810467361281842615397663993866676801797613907650313301532108001 * 3666383715222386989301601 := rfl
  have hBridge15 : (q11EdgeS002G037082F04LogP5 * (q11EdgeS002G037082F04LogY ^ 2)) = N3.frac (278148011022976870936758605646249910210296850334158899438291299058202021369462214451707137191855592830054716200768484969233368402050472001) (2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278148011022976870936758605646249910210296850334158899438291299058202021369462214451707137191855592830054716200768484969233368402050472001 : Int) * 2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601 = (278148011022976870936758605646249910210296850334158899438291299058202021369462214451707137191855592830054716200768484969233368402050472001 : Int) * 2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601 := rfl
  have hBridge19 : (q11EdgeS002G037082F04LogP5 * (q11EdgeS002G037082F04LogY ^ 2)) = q11EdgeS002G037082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04LogY ^ 2) 5 q11EdgeS002G037082F04LogP5 q11EdgeS002G037082F04LogP6 q11EdgeS002G037082F04LogP5_exact hBridge19
def q11EdgeS002G037082F04LogPositive : QI := ⟨((530484048755 : Rat) / 137438953472), ((4243872390119 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082F04LogPositive_exact : logPos q11EdgeS002G037082F04LogArgument q11EdgeS002G037082F04LogK = q11EdgeS002G037082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082F04LogArgument q11EdgeS002G037082F04LogK q11EdgeS002G037082F04LogDown q11EdgeS002G037082F04LogUp q11EdgeS002G037082F04LogY q11EdgeS002G037082F04LogH0 q11EdgeS002G037082F04LogP6 q11EdgeS002G037082F04LogPositive
    q11EdgeS002G037082F04LogDown_exact q11EdgeS002G037082F04LogUp_exact q11EdgeS002G037082F04LogY_exact q11EdgeS002G037082F04LogH0_exact q11EdgeS002G037082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F04LogDown = N3.frac (815268703025) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082F04LogUp = N3.frac (407634351513) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G037082F04LogY = N3.frac (-284242924751) (1914780330801) := rfl
  have hBridge7 : q11EdgeS002G037082F04LogH0 = N3.frac (256963410486599368720196829344157616407468872825399079165243693956107654369674294584907716486785521167764131358835493509475212) (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385) := rfl
  have hBridge8 : q11EdgeS002G037082F04LogP6 = N3.frac (278148011022976870936758605646249910210296850334158899438291299058202021369462214451707137191855592830054716200768484969233368402050472001) (2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815268703025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815268703024 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914780330801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914780330800 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284242924751 : Int) * 1 < (0 : Int) * 1914780330801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284242924750 rfl
  have hBridge16 : q11EdgeS002G037082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082F04LogY) = N3.frac (284242924751) (1914780330801) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284242924751) (1914780330801))
  have hInt18 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284242924751 : Int) * (256963410486599368720196829344157616407468872825399079165243693956107654369674294584907716486785521167764131358835493509475212 : Int) * (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 : Int) = (-73040031350702788657019010537180182041991697772884699220711055195743181497854446852076930837632618979165097636746356560601711590015772212 : Int) * 1914780330801 * 255064669321940977799568704763489304724220213556627887013804497029934093509406928100637638670568692081354445370621089861580385 := rfl
  have hBridge22 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0) = N3.frac (-73040031350702788657019010537180182041991697772884699220711055195743181497854446852076930837632618979165097636746356560601711590015772212) (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73040031350702788657019010537180182041991697772884699220711055195743181497854446852076930837632618979165097636746356560601711590015772212 : Int) * (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 : Int) = (-146080062701405577314038021074360364083983395545769398441422110391486362995708893704153861675265237958330195273492713121203423180031544424 : Int) * 1 * 488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) = N3.frac (-146080062701405577314038021074360364083983395545769398441422110391486362995708893704153861675265237958330195273492713121203423180031544424) (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4651001174497440138511402068560981246424753636121793833214061589927396687188011932533448842745647602025841389888045647008671226080161881135901878164911610220401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284242924751 : Int) * (278148011022976870936758605646249910210296850334158899438291299058202021369462214451707137191855592830054716200768484969233368402050472001 : Int) * (4651001174497440138511402068560981246424753636121793833214061589927396687188011932533448842745647602025841389888045647008671226080161881135901878164911610220401 : Int) = (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751 : Int) * 1914780330801 * 2428999869949474174242156151140853932503541874271528991486228014336729711289801809166442394780255155329936468727337791044716683220442220584294209601 := rfl
  have hBridge32 : ((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) = N3.frac (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751) (4651001174497440138511402068560981246424753636121793833214061589927396687188011932533448842745647602025841389888045647008671226080161881135901878164911610220401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914780330801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284242924751 : Int) * (-284242924751 : Int) * (3666383715222386989301601 : Int) = (80794040271002648412001 : Int) * 1914780330801 * 1914780330801 := rfl
  have hBridge37 : (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) = N3.frac (80794040271002648412001) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082F04LogY ^ 2) = (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogY) := pow_two q11EdgeS002G037082F04LogY
  have hBridge39 : (q11EdgeS002G037082F04LogY ^ 2) = N3.frac (80794040271002648412001) (3666383715222386989301601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3666383715222386989301601 - (80794040271002648412001 : Int) * 1) * (3666383715222386989301601 : Int) = (3585589674951384340889600 : Int) * 1 * 3666383715222386989301601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2)) = N3.frac (3585589674951384340889600) (3666383715222386989301601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4651001174497440138511402068560981246424753636121793833214061589927396687188011932533448842745647602025841389888045647008671226080161881135901878164911610220401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3666383715222386989301601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4548509671867024920827168469168021060441597246336383464844002428092207797101855918199724352542291164538133046797804639197680019244494948144722464843287337369600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3585589674951384340889600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751 : Int) * 3666383715222386989301601 * (4548509671867024920827168469168021060441597246336383464844002428092207797101855918199724352542291164538133046797804639197680019244494948144722464843287337369600 : Int) = (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751 : Int) * 4651001174497440138511402068560981246424753636121793833214061589927396687188011932533448842745647602025841389888045647008671226080161881135901878164911610220401 * (3585589674951384340889600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))) = N3.frac (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751) (4548509671867024920827168469168021060441597246336383464844002428092207797101855918199724352542291164538133046797804639197680019244494948144722464843287337369600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4548509671867024920827168469168021060441597246336383464844002428092207797101855918199724352542291164538133046797804639197680019244494948144722464843287337369600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751 : Int) * (2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800 : Int) = (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751 : Int) * 1 * 4548509671867024920827168469168021060441597246336383464844002428092207797101855918199724352542291164538133046797804639197680019244494948144722464843287337369600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2)))) = N3.frac (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751) (2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G037082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G037082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G037082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407634351513 : Int) * 1099511627776 - (815268703025 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G037082F04LogUp - q11EdgeS002G037082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815268703025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815268703025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815268703025 : Int) = (1 : Int) * 1099511627776 * (815268703025 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082F04LogUp - q11EdgeS002G037082F04LogDown) / q11EdgeS002G037082F04LogDown) = N3.frac (1) (815268703025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3573829027895519580649918082917730833204112122121444150948859050643877554865743935728354848426085914994247393912560787941034300834960316399424793805440050790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146080062701405577314038021074360364083983395545769398441422110391486362995708893704153861675265237958330195273492713121203423180031544424 : Int) * 2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800 - (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751 : Int) * 488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385) * (3573829027895519580649918082917730833204112122121444150948859050643877554865743935728354848426085914994247393912560787941034300834960316399424793805440050790400 : Int) = (-1068945233876098168738738176000914370062502404008814144109415859570412596512894503859619436750061403964841521301795494345859096823345148373078002136365049255283 : Int) * 488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 * 2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) = N3.frac (-1068945233876098168738738176000914370062502404008814144109415859570412596512894503859619436750061403964841521301795494345859096823345148373078002136365049255283) (3573829027895519580649918082917730833204112122121444150948859050643877554865743935728354848426085914994247393912560787941034300834960316399424793805440050790400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3573829027895519580649918082917730833204112122121444150948859050643877554865743935728354848426085914994247393912560787941034300834960316399424793805440050790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (68165379102621451962469445856432549156267397348812945384003811848523665520968321528021904915353506374249408605815139540501295105647283866871353031262208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1068945233876098168738738176000914370062502404008814144109415859570412596512894503859619436750061403964841521301795494345859096823345148373078002136365049255283 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 3573829027895519580649918082917730833204112122121444150948859050643877554865743935728354848426085914994247393912560787941034300834960316399424793805440050790400) * (68165379102621451962469445856432549156267397348812945384003811848523665520968321528021904915353506374249408605815139540501295105647283866871353031262208000000000000000000000 : Int) = (263103329716841106948955149803956532011314682167605215432454589934939103766354769997966867647494927209948599649988652546883867082549740363391666211256431638727255082283942041 : Int) * 3573829027895519580649918082917730833204112122121444150948859050643877554865743935728354848426085914994247393912560787941034300834960316399424793805440050790400 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) + ((q11EdgeS002G037082F04LogK : Rat) * L2.lo)) = N3.frac (263103329716841106948955149803956532011314682167605215432454589934939103766354769997966867647494927209948599649988652546883867082549740363391666211256431638727255082283942041) (68165379102621451962469445856432549156267397348812945384003811848523665520968321528021904915353506374249408605815139540501295105647283866871353031262208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146080062701405577314038021074360364083983395545769398441422110391486362995708893704153861675265237958330195273492713121203423180031544424 : Int) * 2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800 + (79061604166844333257690515224558696953245914214904637257915209886218554329476142191734416520314242722851737828267697081482074884862293427084275396751 : Int) * 488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385) * (8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600 : Int) = (-2494205545131110629833530633445736418499075165030096298679336332439584519364484443922953643010757554768992436403276742733041447323603463714858519852900428686153 : Int) * 488392811899913821838455561582161155366867872590730810242354226876518625569170264793860160392663030086329774110889733491984036890952938385 * 2274254835933512460413584234584010530220798623168191732422001214046103898550927959099862176271145582269066523398902319598840009622247474072361232421643668684800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) = N3.frac (-2494205545131110629833530633445736418499075165030096298679336332439584519364484443922953643010757554768992436403276742733041447323603463714858519852900428686153) (8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815268703025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2494205545131110629833530633445736418499075165030096298679336332439584519364484443922953643010757554768992436403276742733041447323603463714858519852900428686153 : Int) * 815268703025 + (1 : Int) * 8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600) * (8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600 : Int) = (-2494205545120882180774365451932522675043283884612927122811699139917317733287315015310543344871230047530061895993035277747551947247424069561529390338776589017929 : Int) * 8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600 * 815268703025 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) + ((q11EdgeS002G037082F04LogUp - q11EdgeS002G037082F04LogDown) / q11EdgeS002G037082F04LogDown)) = N3.frac (-2494205545120882180774365451932522675043283884612927122811699139917317733287315015310543344871230047530061895993035277747551947247424069561529390338776589017929) (8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (159052551239450054579095373665009281364623927147230205896008894313221886215592750232051111469158181539915286746901992261169688579843662356033157072945152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2494205545120882180774365451932522675043283884612927122811699139917317733287315015310543344871230047530061895993035277747551947247424069561529390338776589017929 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600) * (159052551239450054579095373665009281364623927147230205896008894313221886215592750232051111469158181539915286746901992261169688579843662356033157072945152000000000000000000000 : Int) = (613907769350549531523614438385468660776129838261337563625214339827452231183919241066605797154489995374037220345005249672944198990176888630992916175653726785821879197096296091 : Int) * 8338934398422879021516475526808038610809594951616703018880671118169047628020069183366161312994200468319910585795975171862413368614907404931991185546026785177600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) + ((q11EdgeS002G037082F04LogUp - q11EdgeS002G037082F04LogDown) / q11EdgeS002G037082F04LogDown)) + ((q11EdgeS002G037082F04LogK : Rat) * L2.hi)) = N3.frac (613907769350549531523614438385468660776129838261337563625214339827452231183919241066605797154489995374037220345005249672944198990176888630992916175653726785821879197096296091) (159052551239450054579095373665009281364623927147230205896008894313221886215592750232051111469158181539915286746901992261169688579843662356033157072945152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (68165379102621451962469445856432549156267397348812945384003811848523665520968321528021904915353506374249408605815139540501295105647283866871353031262208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243872390040 : Int) * 68165379102621451962469445856432549156267397348812945384003811848523665520968321528021904915353506374249408605815139540501295105647283866871353031262208000000000000000000000 ≤ (263103329716841106948955149803956532011314682167605215432454589934939103766354769997966867647494927209948599649988652546883867082549740363391666211256431638727255082283942041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24826892855126136153396701050152407834536392181059384502881077605933124113132411018190197333006491433526737589830212649196306105278510180072342358663076418385933325949730816 rfl
  have hInt115 : (263103329716841106948955149803956532011314682167605215432454589934939103766354769997966867647494927209948599649988652546883867082549740363391666211256431638727255082283942041 : Int) * 1099511627776 < ((4243872390040 : Int)+1) * 68165379102621451962469445856432549156267397348812945384003811848523665520968321528021904915353506374249408605815139540501295105647283866871353031262208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43338486247495315809072744806280141321731005167753560881122734242590541407835910509831707582347014940722671015984926891304989000368773686799010672599131581614066674050269183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) + ((q11EdgeS002G037082F04LogK : Rat) * L2.lo))) = N3.frac (4243872390040) 1099511627776 := root129_rdn_cert (4243872390040 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (159052551239450054579095373665009281364623927147230205896008894313221886215592750232051111469158181539915286746901992261169688579843662356033157072945152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243872390119 : Int)-1) * 159052551239450054579095373665009281364623927147230205896008894313221886215592750232051111469158181539915286746901992261169688579843662356033157072945152000000000000000000000 < (613907769350549531523614438385468660776129838261337563625214339827452231183919241066605797154489995374037220345005249672944198990176888630992916175653726785821879197096296091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311307172502618223452185057179637719511089112864314539805296878269613062536904496589427599540324526819549858022302390993811165072083001090787438978977994580447635875823615 rfl
  have hInt119 : (613907769350549531523614438385468660776129838261337563625214339827452231183919241066605797154489995374037220345005249672944198990176888630992916175653726785821879197096296091 : Int) * 1099511627776 ≤ (4243872390119 : Int) * 159052551239450054579095373665009281364623927147230205896008894313221886215592750232051111469158181539915286746901992261169688579843662356033157072945152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133741244066947436355643188607829643645112838034365891356203597434952273153055845735461683869617857013095736888879689870175877414771579354942369633966174005419552364124176384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) + ((q11EdgeS002G037082F04LogUp - q11EdgeS002G037082F04LogDown) / q11EdgeS002G037082F04LogDown)) + ((q11EdgeS002G037082F04LogK : Rat) * L2.hi))) = N3.frac (4243872390119) 1099511627776 := root129_rup_cert (4243872390119 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082F04LogPositive.lo = N3.frac (530484048755) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G037082F04LogPositive.hi = N3.frac (4243872390119) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243872390040 : Int) * 137438953472 = (530484048755 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) + ((q11EdgeS002G037082F04LogK : Rat) * L2.lo))) = q11EdgeS002G037082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243872390119 : Int) * 1099511627776 = (4243872390119 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082F04LogY * q11EdgeS002G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F04LogY) * q11EdgeS002G037082F04LogP6) / ((1 : Rat) - (q11EdgeS002G037082F04LogY ^ 2))))) + ((q11EdgeS002G037082F04LogUp - q11EdgeS002G037082F04LogDown) / q11EdgeS002G037082F04LogDown)) + ((q11EdgeS002G037082F04LogK : Rat) * L2.hi))) = q11EdgeS002G037082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082F04LogValue : QI := ⟨((530484048755 : Rat) / 137438953472), ((4243872390119 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082F04LogValue_exact : logI q11EdgeS002G037082F04LogArgument = q11EdgeS002G037082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082F04LogArgument q11EdgeS002G037082F04LogK q11EdgeS002G037082F04LogPositive q11EdgeS002G037082F04LogValue q11EdgeS002G037082F04LogK_exact q11EdgeS002G037082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F04LogArgument = N3.frac (1205827144880923093437285818619179740011568601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (1205827144880923093437285818619179740011568601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1205827144880923093437285818619179740011568600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F04LogPositive.lo = N3.frac (530484048755) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G037082F04LogPositive.hi = N3.frac (4243872390119) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082F04LogValue.lo = N3.frac (530484048755) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G037082F04LogValue.hi = N3.frac (4243872390119) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (530484048755 : Int) * 137438953472 = (530484048755 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G037082F04LogPositive.lo = q11EdgeS002G037082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4243872390119 : Int) * 1099511627776 = (4243872390119 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082F04LogPositive.hi = q11EdgeS002G037082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082F04AtanMagnitude : Rat := ((34709603231071320366949 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082F04AtanReduced : Rat := ((1034692428950000000000 : Rat) / 34709603231071320366949)
def q11EdgeS002G037082F04AtanRatio : Rat := ((1034692428950000000000 : Rat) / 34709603231071320366949)
def q11EdgeS002G037082F04AtanDown : Rat := ((8194103727 : Rat) / 274877906944)
def q11EdgeS002G037082F04AtanUp : Rat := ((32776414909 : Rat) / 1099511627776)
def q11EdgeS002G037082F04AtanIndex : Nat := 0
theorem q11EdgeS002G037082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082F04AtanArgument = q11EdgeS002G037082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082F04AtanArgument = N3.frac (34709603231071320366949) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (34709603231071320366949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34709603231071320366949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082F04AtanMagnitude = N3.frac (34709603231071320366949) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34709603231071320366949 : Int) * 1034692428950000000000 = (34709603231071320366949 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082F04AtanArgument = q11EdgeS002G037082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082F04AtanMagnitude = q11EdgeS002G037082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G037082F04AtanMagnitude = N3.frac (34709603231071320366949) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (34709603231071320366949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33674910802121320366948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (34709603231071320366949 : Int) = (1034692428950000000000 : Int) * 1 * (34709603231071320366949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082F04AtanMagnitude) = N3.frac (1034692428950000000000) (34709603231071320366949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082F04AtanReduced = N3.frac (1034692428950000000000) (34709603231071320366949) := rfl
  have hInt14 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 34709603231071320366949 = (1034692428950000000000 : Int) * 34709603231071320366949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082F04AtanMagnitude) = q11EdgeS002G037082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082F04AtanIndex_exact : atIdx q11EdgeS002G037082F04AtanReduced = q11EdgeS002G037082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G037082F04AtanReduced = N3.frac (1034692428950000000000) (34709603231071320366949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34709603231071320366949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34709603231071320366948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1034692428950000000000 : Int) * 8 < (1 : Int) * 34709603231071320366949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26432063799471320366948 rfl
  have hBridge13 : q11EdgeS002G037082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082F04AtanIndex]
theorem q11EdgeS002G037082F04AtanRatio_exact : (q11EdgeS002G037082F04AtanReduced - (q11EdgeS002G037082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082F04AtanReduced * ((q11EdgeS002G037082F04AtanIndex : Rat) / 4)) = q11EdgeS002G037082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G037082F04AtanReduced = N3.frac (1034692428950000000000) (34709603231071320366949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 1 - (0 : Int) * 34709603231071320366949) * (34709603231071320366949 : Int) = (1034692428950000000000 : Int) * 34709603231071320366949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082F04AtanReduced - ((q11EdgeS002G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1034692428950000000000) (34709603231071320366949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34709603231071320366949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082F04AtanReduced * ((q11EdgeS002G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082F04AtanReduced * ((q11EdgeS002G037082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1034692428950000000000 : Int) * 1 * (34709603231071320366949 : Int) = (1034692428950000000000 : Int) * 34709603231071320366949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F04AtanReduced - ((q11EdgeS002G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F04AtanReduced * ((q11EdgeS002G037082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1034692428950000000000) (34709603231071320366949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082F04AtanRatio = N3.frac (1034692428950000000000) (34709603231071320366949) := rfl
  have hInt35 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34709603231071320366949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1034692428950000000000 : Int) * 34709603231071320366949 = (1034692428950000000000 : Int) * 34709603231071320366949 := rfl
  have hBridge38 : ((q11EdgeS002G037082F04AtanReduced - ((q11EdgeS002G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F04AtanReduced * ((q11EdgeS002G037082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082F04AtanDown_exact : rdn q11EdgeS002G037082F04AtanRatio = q11EdgeS002G037082F04AtanDown := by
  have hBridge1 : q11EdgeS002G037082F04AtanRatio = N3.frac (1034692428950000000000) (34709603231071320366949) := rfl
  have hInt2 : 0 < (34709603231071320366949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32776414908 : Int) * 34709603231071320366949 ≤ (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8666732828688765924308 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 < ((32776414908 : Int)+1) * 34709603231071320366949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042870402382554442640 rfl
  have hBridge5 : (rdn q11EdgeS002G037082F04AtanRatio) = N3.frac (32776414908) 1099511627776 := root129_rdn_cert (32776414908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32776414908 : Int) * 274877906944 = (8194103727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082F04AtanRatio) = q11EdgeS002G037082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082F04AtanUp_exact : rup q11EdgeS002G037082F04AtanRatio = q11EdgeS002G037082F04AtanUp := by
  have hBridge1 : q11EdgeS002G037082F04AtanRatio = N3.frac (1034692428950000000000) (34709603231071320366949) := rfl
  have hInt2 : 0 < (34709603231071320366949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32776414909 : Int)-1) * 34709603231071320366949 < (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8666732828688765924307 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 ≤ (32776414909 : Int) * 34709603231071320366949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26042870402382554442641 rfl
  have hBridge5 : (rup q11EdgeS002G037082F04AtanRatio) = N3.frac (32776414909) 1099511627776 := root129_rup_cert (32776414909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F04AtanUp = N3.frac (32776414909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32776414909 : Int) * 1099511627776 = (32776414909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082F04AtanRatio) = q11EdgeS002G037082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082F04AtanH0 : Rat := ((947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G037082F04AtanH1 : Rat := ((12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G037082F04AtanH2 : Rat := ((33193586217146882865718712593832116291600830326502502948613834177203517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G037082F04AtanH3 : Rat := ((62755525932123361731003336625582101451449600711 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G037082F04AtanH4 : Rat := ((830532210962058039995735 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G037082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F04AtanP1 : Rat := ((67143335888835290529 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G037082F04AtanP2 : Rat := ((4508227554280957133650122119771837099841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G037082F04AtanP3 : Rat := ((302697436940388736925467573858851958523782873564236014705889 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G037082F04AtanP4 : Rat := ((20324115681178060298907619182589460996569905139873351135044623474848965802225281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G037082F04AtanP5 : Rat := ((1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G037082F04AtanP6 : Rat := ((91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G037082F04AtanH6_exact : hsum (-q11EdgeS002G037082F04AtanDown ^ 2) 6 0 = q11EdgeS002G037082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge8 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (-67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082F04AtanH5_exact : hsum (-q11EdgeS002G037082F04AtanDown ^ 2) 5 1 = q11EdgeS002G037082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge8 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (-67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-67143335888835290529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH6)) = q11EdgeS002G037082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F04AtanDown ^ 2) 5 0 q11EdgeS002G037082F04AtanH6 q11EdgeS002G037082F04AtanH5 q11EdgeS002G037082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ba5ddcd8dec7ddc : q11EdgeS002G037082F04AtanH4 = N3.frac (830532210962058039995735) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanH4_exact : hsum (-q11EdgeS002G037082F04AtanDown ^ 2) 4 2 = q11EdgeS002G037082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge8 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (-67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F04AtanH4 = N3.frac (830532210962058039995735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3ba5ddcd8dec7ddc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67143335888835290529 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-67143335888835290529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH5) = N3.frac (-67143335888835290529) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-67143335888835290529 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830532210962058039995735 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH5)) = N3.frac (830532210962058039995735) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830532210962058039995735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830532210962058039995735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH5)) = q11EdgeS002G037082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F04AtanDown ^ 2) 4 1 q11EdgeS002G037082F04AtanH5 q11EdgeS002G037082F04AtanH4 q11EdgeS002G037082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cb77224336706eb7 : q11EdgeS002G037082F04AtanH3 = N3.frac (62755525932123361731003336625582101451449600711) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanH3_exact : hsum (-q11EdgeS002G037082F04AtanDown ^ 2) 3 3 = q11EdgeS002G037082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge8 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (-67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F04AtanH3 = N3.frac (62755525932123361731003336625582101451449600711) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cb77224336706eb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F04AtanH4 = N3.frac (830532210962058039995735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3ba5ddcd8dec7ddc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67143335888835290529 : Int) * (830532210962058039995735 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-6196078134124719365892290027954935627321535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH4) = N3.frac (-6196078134124719365892290027954935627321535) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-6196078134124719365892290027954935627321535 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62755525932123361731003336625582101451449600711 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH4)) = N3.frac (62755525932123361731003336625582101451449600711) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62755525932123361731003336625582101451449600711 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62755525932123361731003336625582101451449600711 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH4)) = q11EdgeS002G037082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F04AtanDown ^ 2) 3 2 q11EdgeS002G037082F04AtanH4 q11EdgeS002G037082F04AtanH3 q11EdgeS002G037082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_623491cfbf6b7eb1 : q11EdgeS002G037082F04AtanH2 = N3.frac (33193586217146882865718712593832116291600830326502502948613834177203517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanH2_exact : hsum (-q11EdgeS002G037082F04AtanDown ^ 2) 2 4 = q11EdgeS002G037082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge8 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (-67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F04AtanH2 = N3.frac (33193586217146882865718712593832116291600830326502502948613834177203517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_623491cfbf6b7eb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F04AtanH3 = N3.frac (62755525932123361731003336625582101451449600711) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cb77224336706eb7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-67143335888835290529 : Int) * (62755525932123361731003336625582101451449600711 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-4213615356541072262209998675213739664026320413496469621162729966119 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH3) = N3.frac (-4213615356541072262209998675213739664026320413496469621162729966119) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-4213615356541072262209998675213739664026320413496469621162729966119 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33193586217146882865718712593832116291600830326502502948613834177203517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH3)) = N3.frac (33193586217146882865718712593832116291600830326502502948613834177203517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33193586217146882865718712593832116291600830326502502948613834177203517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33193586217146882865718712593832116291600830326502502948613834177203517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH3)) = q11EdgeS002G037082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F04AtanDown ^ 2) 2 3 q11EdgeS002G037082F04AtanH3 q11EdgeS002G037082F04AtanH2 q11EdgeS002G037082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27b32b4ad086ad57 : q11EdgeS002G037082F04AtanH1 = N3.frac (12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanH1_exact : hsum (-q11EdgeS002G037082F04AtanDown ^ 2) 1 5 = q11EdgeS002G037082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge8 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (-67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F04AtanH1 = N3.frac (12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_27b32b4ad086ad57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F04AtanH2 = N3.frac (33193586217146882865718712593832116291600830326502502948613834177203517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_623491cfbf6b7eb1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-67143335888835290529 : Int) * (33193586217146882865718712593832116291600830326502502948613834177203517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-2228728108732906749475871248874212720656532494386455039571752590571281563832512701455590493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH2) = N3.frac (-2228728108732906749475871248874212720656532494386455039571752590571281563832512701455590493) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-2228728108732906749475871248874212720656532494386455039571752590571281563832512701455590493 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH2)) = N3.frac (12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH2)) = q11EdgeS002G037082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F04AtanDown ^ 2) 1 4 q11EdgeS002G037082F04AtanH2 q11EdgeS002G037082F04AtanH1 q11EdgeS002G037082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f315bf7fdb9f014 : q11EdgeS002G037082F04AtanH0 = N3.frac (947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanH0_exact : hsum (-q11EdgeS002G037082F04AtanDown ^ 2) 0 6 = q11EdgeS002G037082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge8 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (-67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F04AtanH0 = N3.frac (947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3f315bf7fdb9f014
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F04AtanH1 = N3.frac (12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_27b32b4ad086ad57
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-67143335888835290529 : Int) * (12541455429894235571165197826855146833915075707499007938799909910251274961850656571985361064681 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-280691718154748618070069561222930661943434388100276243063470931445438888539289716763985479577281551798567131902083 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH1) = N3.frac (-280691718154748618070069561222930661943434388100276243063470931445438888539289716763985479577281551798567131902083) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-280691718154748618070069561222930661943434388100276243063470931445438888539289716763985479577281551798567131902083 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH1)) = N3.frac (947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F04AtanDown ^ 2)) * q11EdgeS002G037082F04AtanH1)) = q11EdgeS002G037082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F04AtanDown ^ 2) 0 5 q11EdgeS002G037082F04AtanH1 q11EdgeS002G037082F04AtanH0 q11EdgeS002G037082F04AtanH1_exact hBridge33
theorem q11EdgeS002G037082F04AtanP0_exact : (q11EdgeS002G037082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e2c3540fa63d25fc : q11EdgeS002G037082F04AtanP1 = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanP1_exact : (q11EdgeS002G037082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G037082F04AtanP1 = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e2c3540fa63d25fc
  have hBridge2 : q11EdgeS002G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge10 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (67143335888835290529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F04AtanP0 * (q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67143335888835290529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (67143335888835290529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F04AtanP0 * (q11EdgeS002G037082F04AtanDown ^ 2)) = q11EdgeS002G037082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04AtanDown ^ 2) 0 q11EdgeS002G037082F04AtanP0 q11EdgeS002G037082F04AtanP1 q11EdgeS002G037082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48aedf856e0372c1 : q11EdgeS002G037082F04AtanP2 = N3.frac (4508227554280957133650122119771837099841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanP2_exact : (q11EdgeS002G037082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G037082F04AtanP2 = N3.frac (4508227554280957133650122119771837099841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48aedf856e0372c1
  have hBridge2 : q11EdgeS002G037082F04AtanP1 = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e2c3540fa63d25fc
  have hBridge3 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge10 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67143335888835290529 : Int) * (67143335888835290529 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4508227554280957133650122119771837099841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F04AtanP1 * (q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (4508227554280957133650122119771837099841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4508227554280957133650122119771837099841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4508227554280957133650122119771837099841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F04AtanP1 * (q11EdgeS002G037082F04AtanDown ^ 2)) = q11EdgeS002G037082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04AtanDown ^ 2) 1 q11EdgeS002G037082F04AtanP1 q11EdgeS002G037082F04AtanP2 q11EdgeS002G037082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_247d351eb9762a15 : q11EdgeS002G037082F04AtanP3 = N3.frac (302697436940388736925467573858851958523782873564236014705889) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanP3_exact : (q11EdgeS002G037082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G037082F04AtanP3 = N3.frac (302697436940388736925467573858851958523782873564236014705889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_247d351eb9762a15
  have hBridge2 : q11EdgeS002G037082F04AtanP2 = N3.frac (4508227554280957133650122119771837099841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48aedf856e0372c1
  have hBridge3 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge10 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4508227554280957133650122119771837099841 : Int) * (67143335888835290529 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (302697436940388736925467573858851958523782873564236014705889 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F04AtanP2 * (q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (302697436940388736925467573858851958523782873564236014705889) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302697436940388736925467573858851958523782873564236014705889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (302697436940388736925467573858851958523782873564236014705889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F04AtanP2 * (q11EdgeS002G037082F04AtanDown ^ 2)) = q11EdgeS002G037082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04AtanDown ^ 2) 2 q11EdgeS002G037082F04AtanP2 q11EdgeS002G037082F04AtanP3 q11EdgeS002G037082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e85121da5f9f4eb : q11EdgeS002G037082F04AtanP4 = N3.frac (20324115681178060298907619182589460996569905139873351135044623474848965802225281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanP4_exact : (q11EdgeS002G037082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G037082F04AtanP4 = N3.frac (20324115681178060298907619182589460996569905139873351135044623474848965802225281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9e85121da5f9f4eb
  have hBridge2 : q11EdgeS002G037082F04AtanP3 = N3.frac (302697436940388736925467573858851958523782873564236014705889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_247d351eb9762a15
  have hBridge3 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge10 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302697436940388736925467573858851958523782873564236014705889 : Int) * (67143335888835290529 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (20324115681178060298907619182589460996569905139873351135044623474848965802225281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F04AtanP3 * (q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (20324115681178060298907619182589460996569905139873351135044623474848965802225281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20324115681178060298907619182589460996569905139873351135044623474848965802225281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (20324115681178060298907619182589460996569905139873351135044623474848965802225281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F04AtanP3 * (q11EdgeS002G037082F04AtanDown ^ 2)) = q11EdgeS002G037082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04AtanDown ^ 2) 3 q11EdgeS002G037082F04AtanP3 q11EdgeS002G037082F04AtanP4 q11EdgeS002G037082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_befeaf4c0266da82 : q11EdgeS002G037082F04AtanP5 = N3.frac (1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanP5_exact : (q11EdgeS002G037082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G037082F04AtanP5 = N3.frac (1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_befeaf4c0266da82
  have hBridge2 : q11EdgeS002G037082F04AtanP4 = N3.frac (20324115681178060298907619182589460996569905139873351135044623474848965802225281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9e85121da5f9f4eb
  have hBridge3 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge10 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20324115681178060298907619182589460996569905139873351135044623474848965802225281 : Int) * (67143335888835290529 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F04AtanP4 * (q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F04AtanP4 * (q11EdgeS002G037082F04AtanDown ^ 2)) = q11EdgeS002G037082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04AtanDown ^ 2) 4 q11EdgeS002G037082F04AtanP4 q11EdgeS002G037082F04AtanP5 q11EdgeS002G037082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e096a619c27331f4 : q11EdgeS002G037082F04AtanP6 = N3.frac (91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanP6_exact : (q11EdgeS002G037082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G037082F04AtanP6 = N3.frac (91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e096a619c27331f4
  have hBridge2 : q11EdgeS002G037082F04AtanP5 = N3.frac (1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_befeaf4c0266da82
  have hBridge3 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8194103727 : Int) * (8194103727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67143335888835290529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F04AtanDown ^ 2) = (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanDown) := pow_two q11EdgeS002G037082F04AtanDown
  have hBridge10 : (q11EdgeS002G037082F04AtanDown ^ 2) = N3.frac (67143335888835290529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1364628925824882963524660371589264624650724055144463780290231832302868004909149830868228192343663649 : Int) * (67143335888835290529 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F04AtanP5 * (q11EdgeS002G037082F04AtanDown ^ 2)) = N3.frac (91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F04AtanP5 * (q11EdgeS002G037082F04AtanDown ^ 2)) = q11EdgeS002G037082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F04AtanDown ^ 2) 5 q11EdgeS002G037082F04AtanP5 q11EdgeS002G037082F04AtanP6 q11EdgeS002G037082F04AtanP5_exact hBridge19
def q11EdgeS002G037082F04AtanSeries : QI := ⟨((7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Rat) / (5005 * 2 ^ 494)), ((7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G037082F04AtanShifted : QI := ⟨((7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Rat) / (5005 * 2 ^ 494)), ((7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G037082F04AtanPositive : QI := ⟨((7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G037082F04AtanValue : QI := ⟨((1694342114849 : Rat) / 1099511627776), ((1694342114851 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6a0cf66557e65e91 : q11EdgeS002G037082F04AtanSeries.lo = N3.frac (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3d81fb97f91a731 : q11EdgeS002G037082F04AtanSeries.hi = N3.frac (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanSeries_exact : atser q11EdgeS002G037082F04AtanRatio = q11EdgeS002G037082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082F04AtanRatio q11EdgeS002G037082F04AtanDown q11EdgeS002G037082F04AtanUp q11EdgeS002G037082F04AtanH0 q11EdgeS002G037082F04AtanP6 q11EdgeS002G037082F04AtanSeries
    q11EdgeS002G037082F04AtanDown_exact q11EdgeS002G037082F04AtanUp_exact q11EdgeS002G037082F04AtanH0_exact q11EdgeS002G037082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F04AtanDown = N3.frac (8194103727) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G037082F04AtanUp = N3.frac (32776414909) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082F04AtanH0 = N3.frac (947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3f315bf7fdb9f014
  have hBridge7 : q11EdgeS002G037082F04AtanP6 = N3.frac (91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e096a619c27331f4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8194103727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8194103727 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8194103727 : Int) * (947830082382587407427394332848482776522787791807474534204442339108217241238112340620391796278591001055110918884855677 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (7766618010613876515104079384692431245400683545279727147182209950843240752754874424722245910086627252054345312832790586762808179 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanH0) = N3.frac (7766618010613876515104079384692431245400683545279727147182209950843240752754874424722245910086627252054345312832790586762808179) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8194103727 : Int) * (91625738330280615905566091952706488334169943336011655699931914364161122520080381922541574545127861169378187871171280321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (750790803941279151747654594114496943796103954140991921286252893137617489270294289851081341292680536899540387507670783933667856367 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanP6) = N3.frac (750790803941279151747654594114496943796103954140991921286252893137617489270294289851081341292680536899540387507670783933667856367) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (750790803941279151747654594114496943796103954140991921286252893137617489270294289851081341292680536899540387507670783933667856367 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (750790803941279151747654594114496943796103954140991921286252893137617489270294289851081341292680536899540387507670783933667856367 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanP6) / (13 : Rat)) = N3.frac (750790803941279151747654594114496943796103954140991921286252893137617489270294289851081341292680536899540387507670783933667856367) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7766618010613876515104079384692431245400683545279727147182209950843240752754874424722245910086627252054345312832790586762808179 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (750790803941279151747654594114496943796103954140991921286252893137617489270294289851081341292680536899540387507670783933667856367 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanH0) - ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanP6) / (13 : Rat))) = N3.frac (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7766618010613876515104079384692431245400683545279727147182209950843240752754874424722245910086627252054345312832790586762808179 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (750790803941279151747654594114496943796103954140991921286252893137617489270294289851081341292680536899540387507670783933667856367 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7628777848343536119027449938816140202177642675451782275151805733260103191970675952150826155761425848774589320899777216090153494076907743558296541574767 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanH0) + ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanP6) / (13 : Rat))) = N3.frac (7628777848343536119027449938816140202177642675451782275151805733260103191970675952150826155761425848774589320899777216090153494076907743558296541574767) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32776414909 : Int) * 274877906944 - (8194103727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G037082F04AtanUp - q11EdgeS002G037082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((7628777848343536119027449938816140202177642675451782275151805733260103191970675952150826155761425848774589320899777216090153494076907743558296541574767 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanH0) + ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F04AtanUp - q11EdgeS002G037082F04AtanDown)) = N3.frac (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082F04AtanSeries.lo = N3.frac (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a0cf66557e65e91
  have hBridge52 : q11EdgeS002G037082F04AtanSeries.hi = N3.frac (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3d81fb97f91a731
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanH0) - ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanP6) / (13 : Rat))) = q11EdgeS002G037082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanH0) + ((q11EdgeS002G037082F04AtanDown * q11EdgeS002G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F04AtanUp - q11EdgeS002G037082F04AtanDown)) = q11EdgeS002G037082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b2fef9402e94b660 : q11EdgeS002G037082F04AtanShifted.lo = N3.frac (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a906ae845efea4b : q11EdgeS002G037082F04AtanShifted.hi = N3.frac (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanShifted_exact : atanS q11EdgeS002G037082F04AtanReduced = q11EdgeS002G037082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082F04AtanReduced q11EdgeS002G037082F04AtanRatio q11EdgeS002G037082F04AtanIndex q11EdgeS002G037082F04AtanSeries q11EdgeS002G037082F04AtanShifted
    q11EdgeS002G037082F04AtanIndex_exact q11EdgeS002G037082F04AtanRatio_exact q11EdgeS002G037082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F04AtanSeries.lo = N3.frac (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a0cf66557e65e91
  have hBridge5 : q11EdgeS002G037082F04AtanSeries.hi = N3.frac (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3d81fb97f91a731
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082F04AtanSeries.lo) = N3.frac (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082F04AtanSeries.hi) = N3.frac (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082F04AtanShifted.lo = N3.frac (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2fef9402e94b660
  have hBridge17 : q11EdgeS002G037082F04AtanShifted.hi = N3.frac (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a906ae845efea4b
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082F04AtanSeries.lo) = q11EdgeS002G037082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082F04AtanSeries.hi) = q11EdgeS002G037082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_611e387b9c0a6174 : q11EdgeS002G037082F04AtanPositive.lo = N3.frac (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a3d20c88b616974 : q11EdgeS002G037082F04AtanPositive.hi = N3.frac (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F04AtanPositive_exact : atanP q11EdgeS002G037082F04AtanMagnitude = q11EdgeS002G037082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082F04AtanMagnitude q11EdgeS002G037082F04AtanReduced q11EdgeS002G037082F04AtanShifted q11EdgeS002G037082F04AtanPositive
    q11EdgeS002G037082F04AtanReduced_exact q11EdgeS002G037082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F04AtanMagnitude = N3.frac (34709603231071320366949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (34709603231071320366949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33674910802121320366948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082F04AtanShifted.lo = N3.frac (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2fef9402e94b660
  have hBridge24 : q11EdgeS002G037082F04AtanShifted.hi = N3.frac (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a906ae845efea4b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (7628777848576357099193818737996899604320328287895940675807167454329470132572218328919309778561271366139222066220200667011072676192577547151974388184687 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F04AtanShifted.hi) = N3.frac (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (7628777848343536118449341019781355255331948637983619628428805688571539412580261224434860689023299245589256688104413202677507395696001239929372292172177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F04AtanShifted.lo) = N3.frac (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082F04AtanPositive.lo = N3.frac (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_611e387b9c0a6174
  have hBridge46 : q11EdgeS002G037082F04AtanPositive.hi = N3.frac (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a3d20c88b616974
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F04AtanShifted.hi) = q11EdgeS002G037082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F04AtanShifted.lo) = q11EdgeS002G037082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082F04AtanValue_exact : atanI q11EdgeS002G037082F04AtanArgument = q11EdgeS002G037082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082F04AtanArgument q11EdgeS002G037082F04AtanMagnitude q11EdgeS002G037082F04AtanPositive q11EdgeS002G037082F04AtanValue
    q11EdgeS002G037082F04AtanMagnitude_exact q11EdgeS002G037082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F04AtanArgument = N3.frac (34709603231071320366949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (34709603231071320366949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34709603231071320366949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F04AtanPositive.lo = N3.frac (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_611e387b9c0a6174
  have hBridge10 : q11EdgeS002G037082F04AtanPositive.hi = N3.frac (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a3d20c88b616974
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1694342114849 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1267322459687171928562076279460492871623464808464726506470201083912017785430660285397857049946919554626947926506095362993922235342068019486598009645709442032894738432 rfl
  have hInt13 : (7524078214957481874710786564004678540667090781711578493304149800308293658676591805902737281208156917094210000496297921071579532262696037256436231142672225151951087757 : Int) * 1099511627776 < ((1694342114849 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3615287382291434670833203137762881303461451974047204934170449098252040199817129379821559214375823356515218882950979683128489364118818814250271468754290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G037082F04AtanPositive.lo) = N3.frac (1694342114849) 1099511627776 := root129_rdn_cert (1694342114849 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1694342114851 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1267322498653426162023528881281100338675891064682746776483281696876258066351555978613054918737538914877720903305115048200415668135340767707519279478469607343075098623 rfl
  have hInt17 : (7524078214961922582528330062857049455076351641724794993531731247733997441245852588255903172970370980634654260813345203901474884752070041393729389909258237384600278899 : Int) * 1099511627776 ≤ (1694342114851 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3615287343325180437371750535942273836409025717829184664157368485287799918896233686606361345585203996264445906151959997921995931325546066029350198921530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G037082F04AtanPositive.hi) = N3.frac (1694342114851) 1099511627776 := root129_rup_cert (1694342114851 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082F04AtanValue.lo = N3.frac (1694342114849) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G037082F04AtanValue.hi = N3.frac (1694342114851) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694342114849 : Int) * 1099511627776 = (1694342114849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082F04AtanPositive.lo) = q11EdgeS002G037082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694342114851 : Int) * 1099511627776 = (1694342114851 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082F04AtanPositive.hi) = q11EdgeS002G037082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082F04 : EV := ⟨⟨((3693942515161 : Rat) / 549755813888), ((7387885030595 : Rat) / 1099511627776)⟩, ⟨((530484048755 : Rat) / 274877906944), ((4243872390119 : Rat) / 2199023255552)⟩, ⟨((1694342114849 : Rat) / 1099511627776), ((1694342114851 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G037082F04AtU_exact : edge q11EdgeS002G037082F04U q11EdgeS002G037082Y = q11EdgeS002G037082F04 := by
  refine q11Edge082_exact q11EdgeS002G037082F04U q11EdgeS002G037082Y q11EdgeS002G037082F04LogArgument q11EdgeS002G037082F04AtanArgument q11EdgeS002G037082F04LogValue q11EdgeS002G037082F04AtanValue q11EdgeS002G037082F04
    q11EdgeS002G037082F04LogArgument_exact q11EdgeS002G037082F04AtanArgument_exact q11EdgeS002G037082F04LogValue_exact q11EdgeS002G037082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F04U = N3.frac (34709603231071320366949) (5040830206232774005000) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (5040830206232774005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040830206232774004999 rfl
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (34709603231071320366949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34709603231071320366949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082F04LogValue.lo = N3.frac (530484048755) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G037082F04LogValue.hi = N3.frac (4243872390119) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (530484048755 : Int) * (274877906944 : Int) = (530484048755 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.lo) = N3.frac (530484048755) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4243872390119 : Int) * (2199023255552 : Int) = (4243872390119 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.hi) = N3.frac (4243872390119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082F04AtanValue.lo = N3.frac (1694342114849) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G037082F04AtanValue.hi = N3.frac (1694342114851) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((530484048755 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255606141811 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.lo) - (1 : Rat)) = N3.frac (255606141811) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385612856349356781749372190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34709603231071320366949 : Int) * (255606141811 : Int) * (1385612856349356781749372190720000 : Int) = (8871987765684759715169378651404639 : Int) * 5040830206232774005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.lo) - (1 : Rat))) = N3.frac (8871987765684759715169378651404639) (1385612856349356781749372190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (1694342114849 : Int) * (8660080352183479885933576192 : Int) = (2739254622320924488247734375 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082F04AtanValue.lo) = N3.frac (2739254622320924488247734375) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385612856349356781749372190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385612856349356781749372190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8871987765684759715169378651404639 : Int) * 8660080352183479885933576192 + (2739254622320924488247734375 : Int) * 1385612856349356781749372190720000) * (1385612856349356781749372190720000 : Int) = (9310268505256107633289016151404639 : Int) * 1385612856349356781749372190720000 * 8660080352183479885933576192 := rfl
  have hBridge57 : ((q11EdgeS002G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F04AtanValue.lo)) = N3.frac (9310268505256107633289016151404639) (1385612856349356781749372190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4243872390119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2044849134567 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.hi) - (1 : Rat)) = N3.frac (2044849134567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34709603231071320366949 : Int) * (2044849134567 : Int) * (11084902850794854253994977525760000 : Int) = (70975902128220136376609663520226083 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.hi) - (1 : Rat))) = N3.frac (70975902128220136376609663520226083) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (1694342114851 : Int) * (8660080352183479885933576192 : Int) = (2739254622324157902088203125 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082F04AtanValue.hi) = N3.frac (2739254622324157902088203125) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70975902128220136376609663520226083 : Int) * 8660080352183479885933576192 + (2739254622324157902088203125 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (74482148044795058491282563520226083 : Int) * 11084902850794854253994977525760000 * 8660080352183479885933576192 := rfl
  have hBridge77 : ((q11EdgeS002G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F04AtanValue.hi)) = N3.frac (74482148044795058491282563520226083) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385612856349356781749372190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7387885030322 : Int) * 1385612856349356781749372190720000 ≤ (9310268505256107633289016151404639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 648557883808129850578728715812864 rfl
  have hInt80 : (9310268505256107633289016151404639 : Int) * 1099511627776 < ((7387885030322 : Int)+1) * 1385612856349356781749372190720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737054972541226931170643474907135 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F04AtanValue.lo))) = N3.frac (7387885030322) 1099511627776 := root129_rdn_cert (7387885030322 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7387885030595 : Int)-1) * 11084902850794854253994977525760000 < (74482148044795058491282563520226083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9570888577766537468137195761041407 rfl
  have hInt84 : (74482148044795058491282563520226083 : Int) * 1099511627776 ≤ (7387885030595 : Int) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1514014273028316785857781764718592 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F04AtanValue.hi))) = N3.frac (7387885030595) 1099511627776 := root129_rup_cert (7387885030595 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082F04.g.lo = N3.frac (3693942515161) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7387885030322 : Int) * 549755813888 = (3693942515161 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F04AtanValue.lo))) = q11EdgeS002G037082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082F04.g.hi = N3.frac (7387885030595) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7387885030595 : Int) * 1099511627776 = (7387885030595 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F04AtanValue.hi))) = q11EdgeS002G037082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082F04.l.lo = N3.frac (530484048755) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (530484048755 : Int) * 274877906944 = (530484048755 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.lo) = q11EdgeS002G037082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082F04.l.hi = N3.frac (4243872390119) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4243872390119 : Int) * 2199023255552 = (4243872390119 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F04LogValue.hi) = q11EdgeS002G037082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082F04.a.lo = N3.frac (1694342114849) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694342114849 : Int) * 1099511627776 = (1694342114849 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G037082F04AtanValue.lo = q11EdgeS002G037082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082F04.a.hi = N3.frac (1694342114851) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694342114851 : Int) * 1099511627776 = (1694342114851 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G037082F04AtanValue.hi = q11EdgeS002G037082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082F04_exact : edge (q11EdgeS002G037082X + frequencyEdge 4) q11EdgeS002G037082Y = q11EdgeS002G037082F04 := by
  rw [q11EdgeS002G037082F04U_exact]
  exact q11EdgeS002G037082F04AtU_exact

end Li2Lean.P0.Q11Data
end
