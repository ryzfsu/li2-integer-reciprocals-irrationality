/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082F00U : Rat := ((3634798337856906830349 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082F00LogArgument : Rat := ((13245459155412936919717886975124769867461801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082F00AtanArgument : Rat := ((1211599445952302276783 : Rat) / 61192046075000000000)
theorem q11EdgeS002G003082F00U_exact : q11EdgeS002G003082X + frequencyEdge 0 = q11EdgeS002G003082F00U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 2 + (1 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (3634798337856906830349 : Int) * 1255141045903107005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G003082X + frequencyEdge 0) = N3.frac (3634798337856906830349) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082F00U = N3.frac (3634798337856906830349) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3634798337856906830349 : Int) * 1255141045903107005000 = (3634798337856906830349 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X + frequencyEdge 0) = q11EdgeS002G003082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082F00LogArgument_exact : q11EdgeS002G003082F00U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082F00LogArgument := by
  have hBridge1 : q11EdgeS002G003082F00U = N3.frac (3634798337856906830349) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3634798337856906830349 : Int) * (3634798337856906830349 : Int) * (1575379045110745365820642712480070025000000 : Int) = (13211758956887332613567261975124769867461801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082F00U * q11EdgeS002G003082F00U) = N3.frac (13211758956887332613567261975124769867461801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00U ^ 2) = (q11EdgeS002G003082F00U * q11EdgeS002G003082F00U) := pow_two q11EdgeS002G003082F00U
  have hBridge8 : (q11EdgeS002G003082F00U ^ 2) = N3.frac (13211758956887332613567261975124769867461801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13211758956887332613567261975124769867461801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (13245459155412936919717886975124769867461801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082F00U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (13245459155412936919717886975124769867461801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082F00LogArgument = N3.frac (13245459155412936919717886975124769867461801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13245459155412936919717886975124769867461801 : Int) * 1575379045110745365820642712480070025000000 = (13245459155412936919717886975124769867461801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082F00U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082F00AtanArgument_exact : q11EdgeS002G003082F00U / q11EdgeS002G003082Y = q11EdgeS002G003082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G003082F00U = N3.frac (3634798337856906830349) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3634798337856906830349 : Int) * 251028209180621401 * (61192046075000000000 : Int) = (1211599445952302276783 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082F00U / q11EdgeS002G003082Y) = N3.frac (1211599445952302276783) (61192046075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082F00AtanArgument = N3.frac (1211599445952302276783) (61192046075000000000) := rfl
  have hInt10 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1211599445952302276783 : Int) * 61192046075000000000 = (1211599445952302276783 : Int) * 61192046075000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082F00U / q11EdgeS002G003082Y) = q11EdgeS002G003082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082F00LogK : Int := 3
def q11EdgeS002G003082F00LogDown : Rat := ((1155558118045 : Rat) / 1099511627776)
def q11EdgeS002G003082F00LogUp : Rat := ((577779059023 : Rat) / 549755813888)
def q11EdgeS002G003082F00LogY : Rat := ((56046490269 : Rat) / 2255069745821)
theorem q11EdgeS002G003082F00LogK_exact : logRed q11EdgeS002G003082F00LogArgument = q11EdgeS002G003082F00LogK := by
  have hBridge1 : q11EdgeS002G003082F00LogArgument = N3.frac (13245459155412936919717886975124769867461801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-68799473959587280325070742685274315221799 : Int) * 13245459155412936919717886975124769867461801 + (578451659030127853750583180670660635849779 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082F00LogArgument.num = (13245459155412936919717886975124769867461801 : Int) ∧ q11EdgeS002G003082F00LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (-68799473959587280325070742685274315221799) (578451659030127853750583180670660635849779) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13245459155412936919717886975124769867461801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13245459155412936919717886975124769867461801 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13245459155412936919717886975124769867461801 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12603032360885962926565141699840560200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13245459155412936919717886975124769867461801 : Int) * 1 * (12603032360885962926565141699840560200000000 : Int) = (13245459155412936919717886975124769867461801 : Int) * 1575379045110745365820642712480070025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082F00LogArgument / pow2z (3 : Int)) = N3.frac (13245459155412936919717886975124769867461801) (12603032360885962926565141699840560200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12603032360885962926565141699840560200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12603032360885962926565141699840560199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13245459155412936919717886975124769867461801 : Int) * 3 ≤ (4 : Int) * 12603032360885962926565141699840560200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10675751977305040947106905873987931197614597 rfl
  have hBridge42 : (q11EdgeS002G003082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12603032360885962926565141699840560200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12603032360885962926565141699840560199999999 rfl
  have hInt45 : (2 : Int) * 12603032360885962926565141699840560200000000 ≤ (13245459155412936919717886975124769867461801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14530312744466884906023377525693189202385403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G003082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G003082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13245459155412936919717886975124769867461801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G003082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G003082F00LogDown_exact : rdn (q11EdgeS002G003082F00LogArgument / pow2z q11EdgeS002G003082F00LogK) = q11EdgeS002G003082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogArgument = N3.frac (13245459155412936919717886975124769867461801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12603032360885962926565141699840560200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13245459155412936919717886975124769867461801 : Int) * 1 * (12603032360885962926565141699840560200000000 : Int) = (13245459155412936919717886975124769867461801 : Int) * 1575379045110745365820642712480070025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F00LogArgument / pow2z q11EdgeS002G003082F00LogK) = N3.frac (13245459155412936919717886975124769867461801) (12603032360885962926565141699840560200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12603032360885962926565141699840560200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1155558118045 : Int) * 12603032360885962926565141699840560200000000 ≤ (13245459155412936919717886975124769867461801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2983845768565659956114516399791786010584576 rfl
  have hInt18 : (13245459155412936919717886975124769867461801 : Int) * 1099511627776 < ((1155558118045 : Int)+1) * 12603032360885962926565141699840560200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9619186592320302970450625300048774189415423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082F00LogArgument / pow2z q11EdgeS002G003082F00LogK)) = N3.frac (1155558118045) 1099511627776 := root129_rdn_cert (1155558118045 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F00LogDown = N3.frac (1155558118045) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155558118045 : Int) * 1099511627776 = (1155558118045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082F00LogArgument / pow2z q11EdgeS002G003082F00LogK)) = q11EdgeS002G003082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F00LogUp_exact : rup (q11EdgeS002G003082F00LogArgument / pow2z q11EdgeS002G003082F00LogK) = q11EdgeS002G003082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogArgument = N3.frac (13245459155412936919717886975124769867461801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12603032360885962926565141699840560200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13245459155412936919717886975124769867461801 : Int) * 1 * (12603032360885962926565141699840560200000000 : Int) = (13245459155412936919717886975124769867461801 : Int) * 1575379045110745365820642712480070025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F00LogArgument / pow2z q11EdgeS002G003082F00LogK) = N3.frac (13245459155412936919717886975124769867461801) (12603032360885962926565141699840560200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12603032360885962926565141699840560200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1155558118046 : Int)-1) * 12603032360885962926565141699840560200000000 < (13245459155412936919717886975124769867461801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2983845768565659956114516399791786010584575 rfl
  have hInt18 : (13245459155412936919717886975124769867461801 : Int) * 1099511627776 ≤ (1155558118046 : Int) * 12603032360885962926565141699840560200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9619186592320302970450625300048774189415424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082F00LogArgument / pow2z q11EdgeS002G003082F00LogK)) = N3.frac (1155558118046) 1099511627776 := root129_rup_cert (1155558118046 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F00LogUp = N3.frac (577779059023) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155558118046 : Int) * 549755813888 = (577779059023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082F00LogArgument / pow2z q11EdgeS002G003082F00LogK)) = q11EdgeS002G003082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F00LogY_exact : logCoordinate q11EdgeS002G003082F00LogDown = q11EdgeS002G003082F00LogY := by
  have hBridge1 : q11EdgeS002G003082F00LogDown = N3.frac (1155558118045) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1155558118045 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56046490269 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082F00LogDown - (1 : Rat)) = N3.frac (56046490269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1155558118045 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255069745821 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082F00LogDown + (1 : Rat)) = N3.frac (2255069745821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56046490269 : Int) * 1099511627776 * (2255069745821 : Int) = (56046490269 : Int) * 1099511627776 * (2255069745821 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082F00LogDown - (1 : Rat)) / (q11EdgeS002G003082F00LogDown + (1 : Rat))) = N3.frac (56046490269) (2255069745821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082F00LogDown = ((q11EdgeS002G003082F00LogDown - (1 : Rat)) / (q11EdgeS002G003082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082F00LogDown = N3.frac (56046490269) (2255069745821) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt23 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56046490269 : Int) * 2255069745821 = (56046490269 : Int) * 2255069745821 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082F00LogDown = q11EdgeS002G003082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082F00LogH0 : Rat := ((17008234465689050314641631668645169640642581786785506176079673397183621002608494495473990359865834273321111750205213237648796 : Rat) / 17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005)
def q11EdgeS002G003082F00LogH1 : Rat := ((3345113294509828623158177791936077312364538188889899110816761772100929024349420572379840961634525893 : Rat) / 10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415)
def q11EdgeS002G003082F00LogH2 : Rat := ((131568383038842447583985521812976936645624674194985104239599342970779648736 : Rat) / 657551655034396780322005128626847017036007247741710444923894775783737604605)
def q11EdgeS002G003082F00LogH3 : Rat := ((25873109016017882569359756815472718428711937045781 : Rat) / 181024748977938630020117106204096381798121029347767)
def q11EdgeS002G003082F00LogH4 : Rat := ((5087909638666576638348700 : Rat) / 45768056026654705922676369)
def q11EdgeS002G003082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F00LogP1 : Rat := ((3141209071473111692361 : Rat) / 5085339558517189546964041)
def q11EdgeS002G003082F00LogP2 : Rat := ((9867194430704968520504903886710689505754321 : Rat) / 25860678425419804288588158029156625971160147049681)
def q11EdgeS002G003082F00LogP3 : Rat := ((30994920655719413097345315187946079636181320752302420456198441881 : Rat) / 131510331006879356064401025725369403407201449548342088984778955156747520921)
def q11EdgeS002G003082F00LogP4 : Rat := ((97361525933335147818199637452177006117045271072181931100844471641972133061771210171041 : Rat) / 668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761)
def q11EdgeS002G003082F00LogP5 : Rat := ((305832908474256983914824141902962267543641194777357315182081660493970756437639037068377108509119223783117801 : Rat) / 3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201)
def q11EdgeS002G003082F00LogP6 : Rat := ((960685106454341932766289225977342281430224702840610771943432482595401214189846928877946160884254897850509702728322414652134818161 : Rat) / 17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241)
theorem q11EdgeS002G003082F00LogH6_exact : hsum (q11EdgeS002G003082F00LogY ^ 2) 6 0 = q11EdgeS002G003082F00LogH6 := by
  have hBridge1 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt2 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge6 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge8 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082F00LogH5_exact : hsum (q11EdgeS002G003082F00LogY ^ 2) 5 1 = q11EdgeS002G003082F00LogH5 := by
  have hBridge1 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt2 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge6 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge8 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141209071473111692361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5085339558517189546964041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH6)) = q11EdgeS002G003082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 5 0 q11EdgeS002G003082F00LogH6 q11EdgeS002G003082F00LogH5 q11EdgeS002G003082F00LogH6_exact hBridge32
theorem q11EdgeS002G003082F00LogH4_exact : hsum (q11EdgeS002G003082F00LogY ^ 2) 4 2 = q11EdgeS002G003082F00LogH4 := by
  have hBridge1 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt2 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge6 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge8 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogH4 = N3.frac (5087909638666576638348700) (45768056026654705922676369) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141209071473111692361 : Int) * (1 : Int) * (5085339558517189546964041 : Int) = (285564461043010153851 : Int) * 5085339558517189546964041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH5) = N3.frac (285564461043010153851) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45768056026654705922676369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5085339558517189546964041 + (285564461043010153851 : Int) * 9) * (45768056026654705922676369 : Int) = (5087909638666576638348700 : Int) * 9 * 5085339558517189546964041 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH5)) = N3.frac (5087909638666576638348700) (45768056026654705922676369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45768056026654705922676369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45768056026654705922676369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5087909638666576638348700 : Int) * 45768056026654705922676369 = (5087909638666576638348700 : Int) * 45768056026654705922676369 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH5)) = q11EdgeS002G003082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 4 1 q11EdgeS002G003082F00LogH5 q11EdgeS002G003082F00LogH4 q11EdgeS002G003082F00LogH5_exact hBridge32
theorem q11EdgeS002G003082F00LogH3_exact : hsum (q11EdgeS002G003082F00LogY ^ 2) 3 3 = q11EdgeS002G003082F00LogH3 := by
  have hBridge1 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt2 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge6 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge8 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogH3 = N3.frac (25873109016017882569359756815472718428711937045781) (181024748977938630020117106204096381798121029347767) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F00LogH4 = N3.frac (5087909638666576638348700) (45768056026654705922676369) := rfl
  have hInt19 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45768056026654705922676369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25860678425419804288588158029156625971160147049681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141209071473111692361 : Int) * (5087909638666576638348700 : Int) * (25860678425419804288588158029156625971160147049681 : Int) = (1775798656868325824514112330870351078827142300 : Int) * 5085339558517189546964041 * 45768056026654705922676369 := rfl
  have hBridge23 : ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH4) = N3.frac (1775798656868325824514112330870351078827142300) (25860678425419804288588158029156625971160147049681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25860678425419804288588158029156625971160147049681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181024748977938630020117106204096381798121029347767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25860678425419804288588158029156625971160147049681 + (1775798656868325824514112330870351078827142300 : Int) * 7) * (181024748977938630020117106204096381798121029347767 : Int) = (25873109016017882569359756815472718428711937045781 : Int) * 7 * 25860678425419804288588158029156625971160147049681 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH4)) = N3.frac (25873109016017882569359756815472718428711937045781) (181024748977938630020117106204096381798121029347767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181024748977938630020117106204096381798121029347767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181024748977938630020117106204096381798121029347767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25873109016017882569359756815472718428711937045781 : Int) * 181024748977938630020117106204096381798121029347767 = (25873109016017882569359756815472718428711937045781 : Int) * 181024748977938630020117106204096381798121029347767 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH4)) = q11EdgeS002G003082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 3 2 q11EdgeS002G003082F00LogH4 q11EdgeS002G003082F00LogH3 q11EdgeS002G003082F00LogH4_exact hBridge32
theorem q11EdgeS002G003082F00LogH2_exact : hsum (q11EdgeS002G003082F00LogY ^ 2) 2 4 = q11EdgeS002G003082F00LogH2 := by
  have hBridge1 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt2 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge6 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge8 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogH2 = N3.frac (131568383038842447583985521812976936645624674194985104239599342970779648736) (657551655034396780322005128626847017036007247741710444923894775783737604605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F00LogH3 = N3.frac (25873109016017882569359756815472718428711937045781) (181024748977938630020117106204096381798121029347767) := rfl
  have hInt19 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181024748977938630020117106204096381798121029347767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131510331006879356064401025725369403407201449548342088984778955156747520921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141209071473111692361 : Int) * (25873109016017882569359756815472718428711937045781 : Int) * (131510331006879356064401025725369403407201449548342088984778955156747520921 : Int) = (11610406392618303916899217521506647684644929328603050964077562806425563 : Int) * 5085339558517189546964041 * 181024748977938630020117106204096381798121029347767 := rfl
  have hBridge23 : ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH3) = N3.frac (11610406392618303916899217521506647684644929328603050964077562806425563) (131510331006879356064401025725369403407201449548342088984778955156747520921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131510331006879356064401025725369403407201449548342088984778955156747520921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (657551655034396780322005128626847017036007247741710444923894775783737604605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131510331006879356064401025725369403407201449548342088984778955156747520921 + (11610406392618303916899217521506647684644929328603050964077562806425563 : Int) * 5) * (657551655034396780322005128626847017036007247741710444923894775783737604605 : Int) = (131568383038842447583985521812976936645624674194985104239599342970779648736 : Int) * 5 * 131510331006879356064401025725369403407201449548342088984778955156747520921 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH3)) = N3.frac (131568383038842447583985521812976936645624674194985104239599342970779648736) (657551655034396780322005128626847017036007247741710444923894775783737604605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (657551655034396780322005128626847017036007247741710444923894775783737604605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (657551655034396780322005128626847017036007247741710444923894775783737604605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131568383038842447583985521812976936645624674194985104239599342970779648736 : Int) * 657551655034396780322005128626847017036007247741710444923894775783737604605 = (131568383038842447583985521812976936645624674194985104239599342970779648736 : Int) * 657551655034396780322005128626847017036007247741710444923894775783737604605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH3)) = q11EdgeS002G003082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 2 3 q11EdgeS002G003082F00LogH3 q11EdgeS002G003082F00LogH2 q11EdgeS002G003082F00LogH3_exact hBridge32
theorem q11EdgeS002G003082F00LogH1_exact : hsum (q11EdgeS002G003082F00LogY ^ 2) 1 5 = q11EdgeS002G003082F00LogH1 := by
  have hBridge1 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt2 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge6 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge8 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogH1 = N3.frac (3345113294509828623158177791936077312364538188889899110816761772100929024349420572379840961634525893) (10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F00LogH2 = N3.frac (131568383038842447583985521812976936645624674194985104239599342970779648736) (657551655034396780322005128626847017036007247741710444923894775783737604605) := rfl
  have hInt19 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (657551655034396780322005128626847017036007247741710444923894775783737604605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3343873443114866640212023698754597829330104325674487371415916616116394716464208954040117643411008805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141209071473111692361 : Int) * (131568383038842447583985521812976936645624674194985104239599342970779648736 : Int) * (3343873443114866640212023698754597829330104325674487371415916616116394716464208954040117643411008805 : Int) = (413283798320660982051364393826494344811287738470579800281718661511435961737206113241106074505696 : Int) * 5085339558517189546964041 * 657551655034396780322005128626847017036007247741710444923894775783737604605 := rfl
  have hBridge23 : ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH2) = N3.frac (413283798320660982051364393826494344811287738470579800281718661511435961737206113241106074505696) (3343873443114866640212023698754597829330104325674487371415916616116394716464208954040117643411008805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3343873443114866640212023698754597829330104325674487371415916616116394716464208954040117643411008805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3343873443114866640212023698754597829330104325674487371415916616116394716464208954040117643411008805 + (413283798320660982051364393826494344811287738470579800281718661511435961737206113241106074505696 : Int) * 3) * (10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415 : Int) = (3345113294509828623158177791936077312364538188889899110816761772100929024349420572379840961634525893 : Int) * 3 * 3343873443114866640212023698754597829330104325674487371415916616116394716464208954040117643411008805 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH2)) = N3.frac (3345113294509828623158177791936077312364538188889899110816761772100929024349420572379840961634525893) (10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3345113294509828623158177791936077312364538188889899110816761772100929024349420572379840961634525893 : Int) * 10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415 = (3345113294509828623158177791936077312364538188889899110816761772100929024349420572379840961634525893 : Int) * 10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH2)) = q11EdgeS002G003082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 1 4 q11EdgeS002G003082F00LogH2 q11EdgeS002G003082F00LogH1 q11EdgeS002G003082F00LogH2_exact hBridge32
theorem q11EdgeS002G003082F00LogH0_exact : hsum (q11EdgeS002G003082F00LogY ^ 2) 0 6 = q11EdgeS002G003082F00LogH0 := by
  have hBridge1 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt2 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge6 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge8 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F00LogH0 = N3.frac (17008234465689050314641631668645169640642581786785506176079673397183621002608494495473990359865834273321111750205213237648796) (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F00LogH1 = N3.frac (3345113294509828623158177791936077312364538188889899110816761772100929024349420572379840961634525893) (10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415) := rfl
  have hInt19 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3141209071473111692361 : Int) * (3345113294509828623158177791936077312364538188889899110816761772100929024349420572379840961634525893 : Int) * (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 : Int) = (3502566741939860127208244659236933572498863831217128533426786784528846740592673233587955810077370524184971873668368267791 : Int) * 5085339558517189546964041 * 10031620329344599920636071096263793487990312977023462114247749848349184149392626862120352930233026415 := rfl
  have hBridge23 : ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH1) = N3.frac (3502566741939860127208244659236933572498863831217128533426786784528846740592673233587955810077370524184971873668368267791) (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 + (3502566741939860127208244659236933572498863831217128533426786784528846740592673233587955810077370524184971873668368267791 : Int) * 1) * (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 : Int) = (17008234465689050314641631668645169640642581786785506176079673397183621002608494495473990359865834273321111750205213237648796 : Int) * 1 * 17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH1)) = N3.frac (17008234465689050314641631668645169640642581786785506176079673397183621002608494495473990359865834273321111750205213237648796) (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17008234465689050314641631668645169640642581786785506176079673397183621002608494495473990359865834273321111750205213237648796 : Int) * 17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 = (17008234465689050314641631668645169640642581786785506176079673397183621002608494495473990359865834273321111750205213237648796 : Int) * 17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F00LogY ^ 2) * q11EdgeS002G003082F00LogH1)) = q11EdgeS002G003082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 0 5 q11EdgeS002G003082F00LogH1 q11EdgeS002G003082F00LogH0 q11EdgeS002G003082F00LogH1_exact hBridge32
theorem q11EdgeS002G003082F00LogP0_exact : (q11EdgeS002G003082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F00LogP0 := by
  have hBridge1 : q11EdgeS002G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082F00LogP1_exact : (q11EdgeS002G003082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F00LogP1 := by
  have hBridge1 : q11EdgeS002G003082F00LogP1 = N3.frac (3141209071473111692361) (5085339558517189546964041) := rfl
  have hBridge2 : q11EdgeS002G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt4 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge8 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge10 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3141209071473111692361 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 1 * 5085339558517189546964041 := rfl
  have hBridge15 : (q11EdgeS002G003082F00LogP0 * (q11EdgeS002G003082F00LogY ^ 2)) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3141209071473111692361 : Int) * 5085339558517189546964041 = (3141209071473111692361 : Int) * 5085339558517189546964041 := rfl
  have hBridge19 : (q11EdgeS002G003082F00LogP0 * (q11EdgeS002G003082F00LogY ^ 2)) = q11EdgeS002G003082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 0 q11EdgeS002G003082F00LogP0 q11EdgeS002G003082F00LogP1 q11EdgeS002G003082F00LogP0_exact hBridge19
theorem q11EdgeS002G003082F00LogP2_exact : (q11EdgeS002G003082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F00LogP2 := by
  have hBridge1 : q11EdgeS002G003082F00LogP2 = N3.frac (9867194430704968520504903886710689505754321) (25860678425419804288588158029156625971160147049681) := rfl
  have hBridge2 : q11EdgeS002G003082F00LogP1 = N3.frac (3141209071473111692361) (5085339558517189546964041) := rfl
  have hBridge3 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt4 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge8 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge10 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge9.trans hBridge8
  have hInt11 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25860678425419804288588158029156625971160147049681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3141209071473111692361 : Int) * (3141209071473111692361 : Int) * (25860678425419804288588158029156625971160147049681 : Int) = (9867194430704968520504903886710689505754321 : Int) * 5085339558517189546964041 * 5085339558517189546964041 := rfl
  have hBridge15 : (q11EdgeS002G003082F00LogP1 * (q11EdgeS002G003082F00LogY ^ 2)) = N3.frac (9867194430704968520504903886710689505754321) (25860678425419804288588158029156625971160147049681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25860678425419804288588158029156625971160147049681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25860678425419804288588158029156625971160147049681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9867194430704968520504903886710689505754321 : Int) * 25860678425419804288588158029156625971160147049681 = (9867194430704968520504903886710689505754321 : Int) * 25860678425419804288588158029156625971160147049681 := rfl
  have hBridge19 : (q11EdgeS002G003082F00LogP1 * (q11EdgeS002G003082F00LogY ^ 2)) = q11EdgeS002G003082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 1 q11EdgeS002G003082F00LogP1 q11EdgeS002G003082F00LogP2 q11EdgeS002G003082F00LogP1_exact hBridge19
theorem q11EdgeS002G003082F00LogP3_exact : (q11EdgeS002G003082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F00LogP3 := by
  have hBridge1 : q11EdgeS002G003082F00LogP3 = N3.frac (30994920655719413097345315187946079636181320752302420456198441881) (131510331006879356064401025725369403407201449548342088984778955156747520921) := rfl
  have hBridge2 : q11EdgeS002G003082F00LogP2 = N3.frac (9867194430704968520504903886710689505754321) (25860678425419804288588158029156625971160147049681) := rfl
  have hBridge3 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt4 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge8 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge10 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge9.trans hBridge8
  have hInt11 : (25860678425419804288588158029156625971160147049681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131510331006879356064401025725369403407201449548342088984778955156747520921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9867194430704968520504903886710689505754321 : Int) * (3141209071473111692361 : Int) * (131510331006879356064401025725369403407201449548342088984778955156747520921 : Int) = (30994920655719413097345315187946079636181320752302420456198441881 : Int) * 25860678425419804288588158029156625971160147049681 * 5085339558517189546964041 := rfl
  have hBridge15 : (q11EdgeS002G003082F00LogP2 * (q11EdgeS002G003082F00LogY ^ 2)) = N3.frac (30994920655719413097345315187946079636181320752302420456198441881) (131510331006879356064401025725369403407201449548342088984778955156747520921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131510331006879356064401025725369403407201449548342088984778955156747520921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131510331006879356064401025725369403407201449548342088984778955156747520921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30994920655719413097345315187946079636181320752302420456198441881 : Int) * 131510331006879356064401025725369403407201449548342088984778955156747520921 = (30994920655719413097345315187946079636181320752302420456198441881 : Int) * 131510331006879356064401025725369403407201449548342088984778955156747520921 := rfl
  have hBridge19 : (q11EdgeS002G003082F00LogP2 * (q11EdgeS002G003082F00LogY ^ 2)) = q11EdgeS002G003082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 2 q11EdgeS002G003082F00LogP2 q11EdgeS002G003082F00LogP3 q11EdgeS002G003082F00LogP2_exact hBridge19
theorem q11EdgeS002G003082F00LogP4_exact : (q11EdgeS002G003082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F00LogP4 := by
  have hBridge1 : q11EdgeS002G003082F00LogP4 = N3.frac (97361525933335147818199637452177006117045271072181931100844471641972133061771210171041) (668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761) := rfl
  have hBridge2 : q11EdgeS002G003082F00LogP3 = N3.frac (30994920655719413097345315187946079636181320752302420456198441881) (131510331006879356064401025725369403407201449548342088984778955156747520921) := rfl
  have hBridge3 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt4 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge8 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge10 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge9.trans hBridge8
  have hInt11 : (131510331006879356064401025725369403407201449548342088984778955156747520921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30994920655719413097345315187946079636181320752302420456198441881 : Int) * (3141209071473111692361 : Int) * (668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761 : Int) = (97361525933335147818199637452177006117045271072181931100844471641972133061771210171041 : Int) * 131510331006879356064401025725369403407201449548342088984778955156747520921 * 5085339558517189546964041 := rfl
  have hBridge15 : (q11EdgeS002G003082F00LogP3 * (q11EdgeS002G003082F00LogY ^ 2)) = N3.frac (97361525933335147818199637452177006117045271072181931100844471641972133061771210171041) (668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97361525933335147818199637452177006117045271072181931100844471641972133061771210171041 : Int) * 668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761 = (97361525933335147818199637452177006117045271072181931100844471641972133061771210171041 : Int) * 668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761 := rfl
  have hBridge19 : (q11EdgeS002G003082F00LogP3 * (q11EdgeS002G003082F00LogY ^ 2)) = q11EdgeS002G003082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 3 q11EdgeS002G003082F00LogP3 q11EdgeS002G003082F00LogP4 q11EdgeS002G003082F00LogP3_exact hBridge19
theorem q11EdgeS002G003082F00LogP5_exact : (q11EdgeS002G003082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F00LogP5 := by
  have hBridge1 : q11EdgeS002G003082F00LogP5 = N3.frac (305832908474256983914824141902962267543641194777357315182081660493970756437639037068377108509119223783117801) (3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201) := rfl
  have hBridge2 : q11EdgeS002G003082F00LogP4 = N3.frac (97361525933335147818199637452177006117045271072181931100844471641972133061771210171041) (668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761) := rfl
  have hBridge3 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt4 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge8 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge10 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge9.trans hBridge8
  have hInt11 : (668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97361525933335147818199637452177006117045271072181931100844471641972133061771210171041 : Int) * (3141209071473111692361 : Int) * (3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201 : Int) = (305832908474256983914824141902962267543641194777357315182081660493970756437639037068377108509119223783117801 : Int) * 668774688622973328042404739750919565866020865134897474283183323223278943292841790808023528682201761 * 5085339558517189546964041 := rfl
  have hBridge15 : (q11EdgeS002G003082F00LogP4 * (q11EdgeS002G003082F00LogY ^ 2)) = N3.frac (305832908474256983914824141902962267543641194777357315182081660493970756437639037068377108509119223783117801) (3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305832908474256983914824141902962267543641194777357315182081660493970756437639037068377108509119223783117801 : Int) * 3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201 = (305832908474256983914824141902962267543641194777357315182081660493970756437639037068377108509119223783117801 : Int) * 3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201 := rfl
  have hBridge19 : (q11EdgeS002G003082F00LogP4 * (q11EdgeS002G003082F00LogY ^ 2)) = q11EdgeS002G003082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 4 q11EdgeS002G003082F00LogP4 q11EdgeS002G003082F00LogP5 q11EdgeS002G003082F00LogP4_exact hBridge19
theorem q11EdgeS002G003082F00LogP6_exact : (q11EdgeS002G003082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F00LogP6 := by
  have hBridge1 : q11EdgeS002G003082F00LogP6 = N3.frac (960685106454341932766289225977342281430224702840610771943432482595401214189846928877946160884254897850509702728322414652134818161) (17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241) := rfl
  have hBridge2 : q11EdgeS002G003082F00LogP5 = N3.frac (305832908474256983914824141902962267543641194777357315182081660493970756437639037068377108509119223783117801) (3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201) := rfl
  have hBridge3 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hInt4 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge8 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge10 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge9.trans hBridge8
  have hInt11 : (3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305832908474256983914824141902962267543641194777357315182081660493970756437639037068377108509119223783117801 : Int) * (3141209071473111692361 : Int) * (17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241 : Int) = (960685106454341932766289225977342281430224702840610771943432482595401214189846928877946160884254897850509702728322414652134818161 : Int) * 3400946379789422090902884684797186541414016584590857809509249322079818431173580364448080480811151380559385355666308973876201 * 5085339558517189546964041 := rfl
  have hBridge15 : (q11EdgeS002G003082F00LogP5 * (q11EdgeS002G003082F00LogY ^ 2)) = N3.frac (960685106454341932766289225977342281430224702840610771943432482595401214189846928877946160884254897850509702728322414652134818161) (17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (960685106454341932766289225977342281430224702840610771943432482595401214189846928877946160884254897850509702728322414652134818161 : Int) * 17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241 = (960685106454341932766289225977342281430224702840610771943432482595401214189846928877946160884254897850509702728322414652134818161 : Int) * 17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241 := rfl
  have hBridge19 : (q11EdgeS002G003082F00LogP5 * (q11EdgeS002G003082F00LogY ^ 2)) = q11EdgeS002G003082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00LogY ^ 2) 5 q11EdgeS002G003082F00LogP5 q11EdgeS002G003082F00LogP6 q11EdgeS002G003082F00LogP5_exact hBridge19
def q11EdgeS002G003082F00LogPositive : QI := ⟨((2341034947655 : Rat) / 1099511627776), ((2341034947657 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082F00LogPositive_exact : logPos q11EdgeS002G003082F00LogArgument q11EdgeS002G003082F00LogK = q11EdgeS002G003082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082F00LogArgument q11EdgeS002G003082F00LogK q11EdgeS002G003082F00LogDown q11EdgeS002G003082F00LogUp q11EdgeS002G003082F00LogY q11EdgeS002G003082F00LogH0 q11EdgeS002G003082F00LogP6 q11EdgeS002G003082F00LogPositive
    q11EdgeS002G003082F00LogDown_exact q11EdgeS002G003082F00LogUp_exact q11EdgeS002G003082F00LogY_exact q11EdgeS002G003082F00LogH0_exact q11EdgeS002G003082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F00LogDown = N3.frac (1155558118045) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082F00LogUp = N3.frac (577779059023) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082F00LogY = N3.frac (56046490269) (2255069745821) := rfl
  have hBridge7 : q11EdgeS002G003082F00LogH0 = N3.frac (17008234465689050314641631668645169640642581786785506176079673397183621002608494495473990359865834273321111750205213237648796) (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005) := rfl
  have hBridge8 : q11EdgeS002G003082F00LogP6 = N3.frac (960685106454341932766289225977342281430224702840610771943432482595401214189846928877946160884254897850509702728322414652134818161) (17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1155558118045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155558118044 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2255069745821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255069745820 rfl
  have hInt15 : (0 : Int) * 2255069745821 ≤ (56046490269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56046490269 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G003082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56046490269 : Int) * (17008234465689050314641631668645169640642581786785506176079673397183621002608494495473990359865834273321111750205213237648796 : Int) * (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 : Int) = (953251847474111772839413597539003732678128687020110504687888815623949986528881010357323065246820288745258376020138042476953229453566124 : Int) * 2255069745821 * 17004731898947110454514423423985932707070082922954289047546246610399092155867901822240402404055756902796926778331544869381005 := rfl
  have hBridge21 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0) = N3.frac (953251847474111772839413597539003732678128687020110504687888815623949986528881010357323065246820288745258376020138042476953229453566124) (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (953251847474111772839413597539003732678128687020110504687888815623949986528881010357323065246820288745258376020138042476953229453566124 : Int) * (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 : Int) = (1906503694948223545678827195078007465356257374040221009375777631247899973057762020714646130493640577490516752040276084953906458907132248 : Int) * 1 * 38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) = N3.frac (1906503694948223545678827195078007465356257374040221009375777631247899973057762020714646130493640577490516752040276084953906458907132248) (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39001357200954235463320963172169329943174240557594857896361191525727719897685212986260988310475008219171499839122228513824291987888651660522816989867728505590861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56046490269 : Int) * (960685106454341932766289225977342281430224702840610771943432482595401214189846928877946160884254897850509702728322414652134818161 : Int) * (39001357200954235463320963172169329943174240557594857896361191525727719897685212986260988310475008219171499839122228513824291987888651660522816989867728505590861 : Int) = (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309 : Int) * 2255069745821 * 17294967161538973786239797959626501848314621657135732409842940452933381794728883887708127022327034915650027566386225398904990823415820424879332688241 := rfl
  have hBridge31 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) = N3.frac (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309) (39001357200954235463320963172169329943174240557594857896361191525727719897685212986260988310475008219171499839122228513824291987888651660522816989867728505590861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2255069745821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56046490269 : Int) * (56046490269 : Int) * (5085339558517189546964041 : Int) = (3141209071473111692361 : Int) * 2255069745821 * 2255069745821 := rfl
  have hBridge36 : (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) = N3.frac (3141209071473111692361) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G003082F00LogY ^ 2) = (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogY) := pow_two q11EdgeS002G003082F00LogY
  have hBridge38 : (q11EdgeS002G003082F00LogY ^ 2) = N3.frac (3141209071473111692361) (5085339558517189546964041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5085339558517189546964041 - (3141209071473111692361 : Int) * 1) * (5085339558517189546964041 : Int) = (5082198349445716435271680 : Int) * 1 * 5085339558517189546964041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2)) = N3.frac (5082198349445716435271680) (5085339558517189546964041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39001357200954235463320963172169329943174240557594857896361191525727719897685212986260988310475008219171499839122228513824291987888651660522816989867728505590861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5085339558517189546964041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38977266102291175263398801177772496691950175350069627804502723380001889643941421194199223683108448698592780479300765345320206993978511423663744441241314818785280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5082198349445716435271680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309 : Int) * 5085339558517189546964041 * (38977266102291175263398801177772496691950175350069627804502723380001889643941421194199223683108448698592780479300765345320206993978511423663744441241314818785280 : Int) = (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309 : Int) * 39001357200954235463320963172169329943174240557594857896361191525727719897685212986260988310475008219171499839122228513824291987888651660522816989867728505590861 * (5082198349445716435271680 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))) = N3.frac (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309) (38977266102291175263398801177772496691950175350069627804502723380001889643941421194199223683108448698592780479300765345320206993978511423663744441241314818785280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38977266102291175263398801177772496691950175350069627804502723380001889643941421194199223683108448698592780479300765345320206993978511423663744441241314818785280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309 : Int) * (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 : Int) = (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309 : Int) * 1 * 38977266102291175263398801177772496691950175350069627804502723380001889643941421194199223683108448698592780479300765345320206993978511423663744441241314818785280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2)))) = N3.frac (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309) (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G003082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G003082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G003082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G003082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((577779059023 : Int) * 1099511627776 - (1155558118045 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G003082F00LogUp - q11EdgeS002G003082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1155558118045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1155558118045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1155558118045 : Int) = (1 : Int) * 1099511627776 * (1155558118045 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G003082F00LogUp - q11EdgeS002G003082F00LogDown) / q11EdgeS002G003082F00LogDown) = N3.frac (1) (1155558118045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1906503694948223545678827195078007465356257374040221009375777631247899973057762020714646130493640577490516752040276084953906458907132248 : Int) * 19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 - (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309 : Int) * 38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105) * (3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528 : Int) = (193784598633560427490760800051672906192572878326745404428514679486142627897872615977075858119865186062001253670636142797995595200948966768462845386932397187671 : Int) * 38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 * 19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) = N3.frac (193784598633560427490760800051672906192572878326745404428514679486142627897872615977075858119865186062001253670636142797995595200948966768462845386932397187671) (3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G003082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((193784598633560427490760800051672906192572878326745404428514679486142627897872615977075858119865186062001253670636142797995595200948966768462845386932397187671 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528) * (1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 : Int) = (3957213988330324901421930783856155297963312199855147819611241385213159197310890255822631478005980218018095197590193717704988137338525708387990605442428438235446881191115030339 : Int) * 3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) + ((q11EdgeS002G003082F00LogK : Rat) * L2.lo)) = N3.frac (3957213988330324901421930783856155297963312199855147819611241385213159197310890255822631478005980218018095197590193717704988137338525708387990605442428438235446881191115030339) (1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1906503694948223545678827195078007465356257374040221009375777631247899973057762020714646130493640577490516752040276084953906458907132248 : Int) * 19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 + (53843028470466504227584481354978656190661348210239708287744166854241666015242040617957344594705300567694181070653004963495457106136570975309 : Int) * 38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105) * (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 : Int) = (968922993167802137561490057199297539418033354343684334523896093851192556064851413593862622629810011545920957542591315125366338146050843769305141146935127888973 : Int) * 38346856441112911030184252612706325784412142346699921328851878527455263563302184275932246974070773058302031873992065299061279590955530105 * 19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) = N3.frac (968922993167802137561490057199297539418033354343684334523896093851192556064851413593862622629810011545920957542591315125366338146050843769305141146935127888973) (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1155558118045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((968922993167802137561490057199297539418033354343684334523896093851192556064851413593862622629810011545920957542591315125366338146050843769305141146935127888973 : Int) * 1155558118045 + (1 : Int) * 19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640) * (3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528 : Int) = (193784598636933452675950863207524128096358567921846559279089574853606276809203703418572963458042528454012176000547091250386967744112484895287025217625227353513 : Int) * 19488633051145587631699400588886248345975087675034813902251361690000944821970710597099611841554224349296390239650382672660103496989255711831872220620657409392640 * 1155558118045 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) + ((q11EdgeS002G003082F00LogUp - q11EdgeS002G003082F00LogDown) / q11EdgeS002G003082F00LogDown)) = N3.frac (193784598636933452675950863207524128096358567921846559279089574853606276809203703418572963458042528454012176000547091250386967744112484895287025217625227353513) (3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G003082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((193784598636933452675950863207524128096358567921846559279089574853606276809203703418572963458042528454012176000547091250386967744112484895287025217625227353513 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528) * (1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 : Int) = (3957213988331933285171360125642796692808705061196830684686429043509975325685315144650669537350920293296506437898403844134531254235609824241500623757212671134607801969567137981 : Int) * 3897726610229117526339880117777249669195017535006962780450272338000188964394142119419922368310844869859278047930076534532020699397851142366374444124131481878528 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) + ((q11EdgeS002G003082F00LogUp - q11EdgeS002G003082F00LogDown) / q11EdgeS002G003082F00LogDown)) + ((q11EdgeS002G003082F00LogK : Rat) * L2.hi)) = N3.frac (3957213988331933285171360125642796692808705061196830684686429043509975325685315144650669537350920293296506437898403844134531254235609824241500623757212671134607801969567137981) (1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341034947655 : Int) * 1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 ≤ (3957213988330324901421930783856155297963312199855147819611241385213159197310890255822631478005980218018095197590193717704988137338525708387990605442428438235446881191115030339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1381500666827169230379891312537698085827305182026792002383015401350542024850620501381648447122272076536607786523301580284937450915225965435200739870715561225364756493515096064 rfl
  have hInt114 : (3957213988330324901421930783856155297963312199855147819611241385213159197310890255822631478005980218018095197590193717704988137338525708387990605442428438235446881191115030339 : Int) * 1099511627776 < ((2341034947655 : Int)+1) * 1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477080213447182617430796762421699072411590966181331576856959735406445053050333802083204061570872182849110581973629750649596955459634389163023158122434902774635243506484903935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) + ((q11EdgeS002G003082F00LogK : Rat) * L2.lo))) = N3.frac (2341034947655) 1099511627776 := root129_rdn_cert (2341034947655 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341034947657 : Int)-1) * 1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 < (3957213988331933285171360125642796692808705061196830684686429043509975325685315144650669537350920293296506437898403844134531254235609824241500623757212671134607801969567137981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291356420976339081495539376019341755592399331805631225741013331727645270113629776751946376971047039566109465620081684840009534626933411248961123053480766908222695606904160255 rfl
  have hInt118 : (3957213988331933285171360125642796692808705061196830684686429043509975325685315144650669537350920293296506437898403844134531254235609824241500623757212671134607801969567137981 : Int) * 1099511627776 ≤ (2341034947657 : Int) * 1858580880274351847810688074959397158238896148208123579239975136756987077900954303464852508693144259385718368496931330934534406374860354598223897993150464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 567224459298012766315148698940055402646496816402492353498961805029341807787324526712906131722097219819608902876849646094524871747926943349262774939669697091777304393095839744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) + ((q11EdgeS002G003082F00LogUp - q11EdgeS002G003082F00LogDown) / q11EdgeS002G003082F00LogDown)) + ((q11EdgeS002G003082F00LogK : Rat) * L2.hi))) = N3.frac (2341034947657) 1099511627776 := root129_rup_cert (2341034947657 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G003082F00LogPositive.lo = N3.frac (2341034947655) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G003082F00LogPositive.hi = N3.frac (2341034947657) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341034947655 : Int) * 1099511627776 = (2341034947655 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) + ((q11EdgeS002G003082F00LogK : Rat) * L2.lo))) = q11EdgeS002G003082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341034947657 : Int) * 1099511627776 = (2341034947657 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082F00LogY * q11EdgeS002G003082F00LogP6) / ((1 : Rat) - (q11EdgeS002G003082F00LogY ^ 2))))) + ((q11EdgeS002G003082F00LogUp - q11EdgeS002G003082F00LogDown) / q11EdgeS002G003082F00LogDown)) + ((q11EdgeS002G003082F00LogK : Rat) * L2.hi))) = q11EdgeS002G003082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G003082F00LogValue : QI := ⟨((2341034947655 : Rat) / 1099511627776), ((2341034947657 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082F00LogValue_exact : logI q11EdgeS002G003082F00LogArgument = q11EdgeS002G003082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082F00LogArgument q11EdgeS002G003082F00LogK q11EdgeS002G003082F00LogPositive q11EdgeS002G003082F00LogValue q11EdgeS002G003082F00LogK_exact q11EdgeS002G003082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F00LogArgument = N3.frac (13245459155412936919717886975124769867461801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (13245459155412936919717886975124769867461801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13245459155412936919717886975124769867461800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F00LogPositive.lo = N3.frac (2341034947655) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082F00LogPositive.hi = N3.frac (2341034947657) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082F00LogValue.lo = N3.frac (2341034947655) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082F00LogValue.hi = N3.frac (2341034947657) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2341034947655 : Int) * 1099511627776 = (2341034947655 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082F00LogPositive.lo = q11EdgeS002G003082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2341034947657 : Int) * 1099511627776 = (2341034947657 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082F00LogPositive.hi = q11EdgeS002G003082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082F00AtanMagnitude : Rat := ((1211599445952302276783 : Rat) / 61192046075000000000)
def q11EdgeS002G003082F00AtanReduced : Rat := ((61192046075000000000 : Rat) / 1211599445952302276783)
def q11EdgeS002G003082F00AtanRatio : Rat := ((61192046075000000000 : Rat) / 1211599445952302276783)
def q11EdgeS002G003082F00AtanDown : Rat := ((27765515415 : Rat) / 549755813888)
def q11EdgeS002G003082F00AtanUp : Rat := ((55531030831 : Rat) / 1099511627776)
def q11EdgeS002G003082F00AtanIndex : Nat := 0
theorem q11EdgeS002G003082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082F00AtanArgument = q11EdgeS002G003082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082F00AtanArgument = N3.frac (1211599445952302276783) (61192046075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt5 : (0 : Int) * 61192046075000000000 ≤ (1211599445952302276783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211599445952302276783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082F00AtanMagnitude = N3.frac (1211599445952302276783) (61192046075000000000) := rfl
  have hInt8 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211599445952302276783 : Int) * 61192046075000000000 = (1211599445952302276783 : Int) * 61192046075000000000 := rfl
  have hBridge11 : q11EdgeS002G003082F00AtanArgument = q11EdgeS002G003082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082F00AtanMagnitude = q11EdgeS002G003082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G003082F00AtanMagnitude = N3.frac (1211599445952302276783) (61192046075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt5 : (1 : Int) * 61192046075000000000 < (1211599445952302276783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150407399877302276782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 61192046075000000000 * (1211599445952302276783 : Int) = (61192046075000000000 : Int) * 1 * (1211599445952302276783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082F00AtanMagnitude) = N3.frac (61192046075000000000) (1211599445952302276783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082F00AtanReduced = N3.frac (61192046075000000000) (1211599445952302276783) := rfl
  have hInt14 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61192046075000000000 : Int) * 1211599445952302276783 = (61192046075000000000 : Int) * 1211599445952302276783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082F00AtanMagnitude) = q11EdgeS002G003082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082F00AtanIndex_exact : atIdx q11EdgeS002G003082F00AtanReduced = q11EdgeS002G003082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G003082F00AtanReduced = N3.frac (61192046075000000000) (1211599445952302276783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1211599445952302276783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211599445952302276782 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (61192046075000000000 : Int) * 8 < (1 : Int) * 1211599445952302276783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 722063077352302276782 rfl
  have hBridge13 : q11EdgeS002G003082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082F00AtanIndex]
theorem q11EdgeS002G003082F00AtanRatio_exact : (q11EdgeS002G003082F00AtanReduced - (q11EdgeS002G003082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082F00AtanReduced * ((q11EdgeS002G003082F00AtanIndex : Rat) / 4)) = q11EdgeS002G003082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G003082F00AtanReduced = N3.frac (61192046075000000000) (1211599445952302276783) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((61192046075000000000 : Int) * 1 - (0 : Int) * 1211599445952302276783) * (1211599445952302276783 : Int) = (61192046075000000000 : Int) * 1211599445952302276783 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082F00AtanReduced - ((q11EdgeS002G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (61192046075000000000) (1211599445952302276783) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61192046075000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1211599445952302276783 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082F00AtanReduced * ((q11EdgeS002G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082F00AtanReduced * ((q11EdgeS002G003082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (61192046075000000000 : Int) * 1 * (1211599445952302276783 : Int) = (61192046075000000000 : Int) * 1211599445952302276783 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F00AtanReduced - ((q11EdgeS002G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F00AtanReduced * ((q11EdgeS002G003082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (61192046075000000000) (1211599445952302276783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082F00AtanRatio = N3.frac (61192046075000000000) (1211599445952302276783) := rfl
  have hInt35 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1211599445952302276783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (61192046075000000000 : Int) * 1211599445952302276783 = (61192046075000000000 : Int) * 1211599445952302276783 := rfl
  have hBridge38 : ((q11EdgeS002G003082F00AtanReduced - ((q11EdgeS002G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F00AtanReduced * ((q11EdgeS002G003082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082F00AtanDown_exact : rdn q11EdgeS002G003082F00AtanRatio = q11EdgeS002G003082F00AtanDown := by
  have hBridge1 : q11EdgeS002G003082F00AtanRatio = N3.frac (61192046075000000000) (1211599445952302276783) := rfl
  have hInt2 : 0 < (1211599445952302276783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55531030830 : Int) * 1211599445952302276783 ≤ (61192046075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79025337684033780110 rfl
  have hInt4 : (61192046075000000000 : Int) * 1099511627776 < ((55531030830 : Int)+1) * 1211599445952302276783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132574108268268496672 rfl
  have hBridge5 : (rdn q11EdgeS002G003082F00AtanRatio) = N3.frac (55531030830) 1099511627776 := root129_rdn_cert (55531030830 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55531030830 : Int) * 549755813888 = (27765515415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082F00AtanRatio) = q11EdgeS002G003082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082F00AtanUp_exact : rup q11EdgeS002G003082F00AtanRatio = q11EdgeS002G003082F00AtanUp := by
  have hBridge1 : q11EdgeS002G003082F00AtanRatio = N3.frac (61192046075000000000) (1211599445952302276783) := rfl
  have hInt2 : 0 < (1211599445952302276783 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55531030831 : Int)-1) * 1211599445952302276783 < (61192046075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79025337684033780109 rfl
  have hInt4 : (61192046075000000000 : Int) * 1099511627776 ≤ (55531030831 : Int) * 1211599445952302276783 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1132574108268268496673 rfl
  have hBridge5 : (rup q11EdgeS002G003082F00AtanRatio) = N3.frac (55531030831) 1099511627776 := root129_rup_cert (55531030831 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F00AtanUp = N3.frac (55531030831) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55531030831 : Int) * 1099511627776 = (55531030831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082F00AtanRatio) = q11EdgeS002G003082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082F00AtanH0 : Rat := ((17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043 : Rat) / (7 * 2 ^ 390))
def q11EdgeS002G003082F00AtanH1 : Rat := ((58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567 : Rat) / (21 * 2 ^ 312))
def q11EdgeS002G003082F00AtanH2 : Rat := ((192897499017406195058528878353204717681071188917987023612396529092326663 : Rat) / (35 * 2 ^ 234))
def q11EdgeS002G003082F00AtanH3 : Rat := ((91163010311346470390274520391726394153183747861 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G003082F00AtanH4 : Rat := ((301600699029444073349269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G003082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F00AtanP1 : Rat := ((770923846260602622225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G003082F00AtanP2 : Rat := ((594323576733241267674677881410546063950625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G003082F00AtanP3 : Rat := ((458178217698548756668501822827754260708773665138435417927640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G003082F00AtanP4 : Rat := ((353220513860992921088018282877207940299599604720661459010494397876600672182437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G003082F00AtanP5 : Rat := ((272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G003082F00AtanP6 : Rat := ((209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G003082F00AtanH6_exact : hsum (-q11EdgeS002G003082F00AtanDown ^ 2) 6 0 = q11EdgeS002G003082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge8 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (-770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082F00AtanH5_exact : hsum (-q11EdgeS002G003082F00AtanDown ^ 2) 5 1 = q11EdgeS002G003082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge8 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (-770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-770923846260602622225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH6)) = q11EdgeS002G003082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F00AtanDown ^ 2) 5 0 q11EdgeS002G003082F00AtanH6 q11EdgeS002G003082F00AtanH5 q11EdgeS002G003082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15514f8b45b6962b : q11EdgeS002G003082F00AtanH4 = N3.frac (301600699029444073349269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanH4_exact : hsum (-q11EdgeS002G003082F00AtanDown ^ 2) 4 2 = q11EdgeS002G003082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge8 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (-770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F00AtanH4 = N3.frac (301600699029444073349269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_15514f8b45b6962b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-770923846260602622225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-70083986023691147475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH5) = N3.frac (-70083986023691147475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-70083986023691147475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301600699029444073349269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH5)) = N3.frac (301600699029444073349269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301600699029444073349269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301600699029444073349269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH5)) = q11EdgeS002G003082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F00AtanDown ^ 2) 4 1 q11EdgeS002G003082F00AtanH5 q11EdgeS002G003082F00AtanH4 q11EdgeS002G003082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_873a7e52d58fa051 : q11EdgeS002G003082F00AtanH3 = N3.frac (91163010311346470390274520391726394153183747861) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanH3_exact : hsum (-q11EdgeS002G003082F00AtanDown ^ 2) 3 3 = q11EdgeS002G003082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge8 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (-770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F00AtanH3 = N3.frac (91163010311346470390274520391726394153183747861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_873a7e52d58fa051
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F00AtanH4 = N3.frac (301600699029444073349269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_15514f8b45b6962b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-770923846260602622225 : Int) * (301600699029444073349269 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-25834574547851713922254521863042082187433725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH4) = N3.frac (-25834574547851713922254521863042082187433725) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-25834574547851713922254521863042082187433725 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91163010311346470390274520391726394153183747861 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH4)) = N3.frac (91163010311346470390274520391726394153183747861) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91163010311346470390274520391726394153183747861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91163010311346470390274520391726394153183747861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH4)) = q11EdgeS002G003082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F00AtanDown ^ 2) 3 2 q11EdgeS002G003082F00AtanH4 q11EdgeS002G003082F00AtanH3 q11EdgeS002G003082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_264b362424f0f2ce : q11EdgeS002G003082F00AtanH2 = N3.frac (192897499017406195058528878353204717681071188917987023612396529092326663) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanH2_exact : hsum (-q11EdgeS002G003082F00AtanDown ^ 2) 2 4 = q11EdgeS002G003082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge8 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (-770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F00AtanH2 = N3.frac (192897499017406195058528878353204717681071188917987023612396529092326663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_264b362424f0f2ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F00AtanH3 = N3.frac (91163010311346470390274520391726394153183747861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_873a7e52d58fa051
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-770923846260602622225 : Int) * (91163010311346470390274520391726394153183747861 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-70279738545918197928857158110398997511972460556759986430829834810725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH3) = N3.frac (-70279738545918197928857158110398997511972460556759986430829834810725) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-70279738545918197928857158110398997511972460556759986430829834810725 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192897499017406195058528878353204717681071188917987023612396529092326663 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH3)) = N3.frac (192897499017406195058528878353204717681071188917987023612396529092326663) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192897499017406195058528878353204717681071188917987023612396529092326663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192897499017406195058528878353204717681071188917987023612396529092326663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH3)) = q11EdgeS002G003082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F00AtanDown ^ 2) 2 3 q11EdgeS002G003082F00AtanH3 q11EdgeS002G003082F00AtanH2 q11EdgeS002G003082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0664a75182e8bb28 : q11EdgeS002G003082F00AtanH1 = N3.frac (58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567) (((21 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanH1_exact : hsum (-q11EdgeS002G003082F00AtanDown ^ 2) 1 5 = q11EdgeS002G003082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge8 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (-770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F00AtanH1 = N3.frac (58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0664a75182e8bb28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F00AtanH2 = N3.frac (192897499017406195058528878353204717681071188917987023612396529092326663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_264b362424f0f2ce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-770923846260602622225 : Int) * (192897499017406195058528878353204717681071188917987023612396529092326663 : Int) * (((7 * 2 ^ 312 : Nat) : Int) : Int) = (-29741856375309919780665538670466238085953758304075021580057464861364177525250945100816777035 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH2) = N3.frac (-29741856375309919780665538670466238085953758304075021580057464861364177525250945100816777035) (((7 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 312 : Nat) : Int) + (-29741856375309919780665538670466238085953758304075021580057464861364177525250945100816777035 : Int) * 3) * (((21 * 2 ^ 312 : Nat) : Int) : Int) = (58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567 : Int) * 3 * ((7 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH2)) = N3.frac (58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567) (((21 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567 : Int) * ((21 * 2 ^ 312 : Nat) : Int) = (58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567 : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH2)) = q11EdgeS002G003082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F00AtanDown ^ 2) 1 4 q11EdgeS002G003082F00AtanH2 q11EdgeS002G003082F00AtanH1 q11EdgeS002G003082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5558c0b8c6443af : q11EdgeS002G003082F00AtanH0 = N3.frac (17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043) (((7 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanH0_exact : hsum (-q11EdgeS002G003082F00AtanDown ^ 2) 0 6 = q11EdgeS002G003082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge8 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (-770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F00AtanH0 = N3.frac (17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5558c0b8c6443af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F00AtanH1 = N3.frac (58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0664a75182e8bb28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-770923846260602622225 : Int) * (58316669944336455306146878162062291919409840508277499113499246569304728094238637204387919233567 : Int) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (-14985903831532647716515261264677954996039059360959839087588857590084574359972449323951546180617592989020357480075525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH1) = N3.frac (-14985903831532647716515261264677954996039059360959839087588857590084574359972449323951546180617592989020357480075525) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 390 : Nat) : Int) + (-14985903831532647716515261264677954996039059360959839087588857590084574359972449323951546180617592989020357480075525 : Int) * 1) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043 : Int) * 1 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH1)) = N3.frac (17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) = (17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F00AtanDown ^ 2)) * q11EdgeS002G003082F00AtanH1)) = q11EdgeS002G003082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F00AtanDown ^ 2) 0 5 q11EdgeS002G003082F00AtanH1 q11EdgeS002G003082F00AtanH0 q11EdgeS002G003082F00AtanH1_exact hBridge33
theorem q11EdgeS002G003082F00AtanP0_exact : (q11EdgeS002G003082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98c58f648045bf86 : q11EdgeS002G003082F00AtanP1 = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanP1_exact : (q11EdgeS002G003082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G003082F00AtanP1 = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98c58f648045bf86
  have hBridge2 : q11EdgeS002G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge10 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (770923846260602622225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F00AtanP0 * (q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (770923846260602622225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (770923846260602622225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F00AtanP0 * (q11EdgeS002G003082F00AtanDown ^ 2)) = q11EdgeS002G003082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00AtanDown ^ 2) 0 q11EdgeS002G003082F00AtanP0 q11EdgeS002G003082F00AtanP1 q11EdgeS002G003082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_39a39473c90e3cb1 : q11EdgeS002G003082F00AtanP2 = N3.frac (594323576733241267674677881410546063950625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanP2_exact : (q11EdgeS002G003082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G003082F00AtanP2 = N3.frac (594323576733241267674677881410546063950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_39a39473c90e3cb1
  have hBridge2 : q11EdgeS002G003082F00AtanP1 = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98c58f648045bf86
  have hBridge3 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge10 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (770923846260602622225 : Int) * (770923846260602622225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (594323576733241267674677881410546063950625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F00AtanP1 * (q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (594323576733241267674677881410546063950625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (594323576733241267674677881410546063950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (594323576733241267674677881410546063950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F00AtanP1 * (q11EdgeS002G003082F00AtanDown ^ 2)) = q11EdgeS002G003082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00AtanDown ^ 2) 1 q11EdgeS002G003082F00AtanP1 q11EdgeS002G003082F00AtanP2 q11EdgeS002G003082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b5580cec4174452 : q11EdgeS002G003082F00AtanP3 = N3.frac (458178217698548756668501822827754260708773665138435417927640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanP3_exact : (q11EdgeS002G003082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G003082F00AtanP3 = N3.frac (458178217698548756668501822827754260708773665138435417927640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8b5580cec4174452
  have hBridge2 : q11EdgeS002G003082F00AtanP2 = N3.frac (594323576733241267674677881410546063950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_39a39473c90e3cb1
  have hBridge3 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge10 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (594323576733241267674677881410546063950625 : Int) * (770923846260602622225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (458178217698548756668501822827754260708773665138435417927640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F00AtanP2 * (q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (458178217698548756668501822827754260708773665138435417927640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (458178217698548756668501822827754260708773665138435417927640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (458178217698548756668501822827754260708773665138435417927640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F00AtanP2 * (q11EdgeS002G003082F00AtanDown ^ 2)) = q11EdgeS002G003082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00AtanDown ^ 2) 2 q11EdgeS002G003082F00AtanP2 q11EdgeS002G003082F00AtanP3 q11EdgeS002G003082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31276d096127b262 : q11EdgeS002G003082F00AtanP4 = N3.frac (353220513860992921088018282877207940299599604720661459010494397876600672182437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanP4_exact : (q11EdgeS002G003082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G003082F00AtanP4 = N3.frac (353220513860992921088018282877207940299599604720661459010494397876600672182437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31276d096127b262
  have hBridge2 : q11EdgeS002G003082F00AtanP3 = N3.frac (458178217698548756668501822827754260708773665138435417927640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8b5580cec4174452
  have hBridge3 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge10 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (458178217698548756668501822827754260708773665138435417927640625 : Int) * (770923846260602622225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (353220513860992921088018282877207940299599604720661459010494397876600672182437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F00AtanP3 * (q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (353220513860992921088018282877207940299599604720661459010494397876600672182437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (353220513860992921088018282877207940299599604720661459010494397876600672182437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (353220513860992921088018282877207940299599604720661459010494397876600672182437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F00AtanP3 * (q11EdgeS002G003082F00AtanDown ^ 2)) = q11EdgeS002G003082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00AtanDown ^ 2) 3 q11EdgeS002G003082F00AtanP3 q11EdgeS002G003082F00AtanP4 q11EdgeS002G003082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c4466d1f4f8f98b8 : q11EdgeS002G003082F00AtanP5 = N3.frac (272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanP5_exact : (q11EdgeS002G003082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G003082F00AtanP5 = N3.frac (272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c4466d1f4f8f98b8
  have hBridge2 : q11EdgeS002G003082F00AtanP4 = N3.frac (353220513860992921088018282877207940299599604720661459010494397876600672182437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31276d096127b262
  have hBridge3 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge10 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (353220513860992921088018282877207940299599604720661459010494397876600672182437890625 : Int) * (770923846260602622225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F00AtanP4 * (q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F00AtanP4 * (q11EdgeS002G003082F00AtanDown ^ 2)) = q11EdgeS002G003082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00AtanDown ^ 2) 4 q11EdgeS002G003082F00AtanP4 q11EdgeS002G003082F00AtanP5 q11EdgeS002G003082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ab379b7027f02f12 : q11EdgeS002G003082F00AtanP6 = N3.frac (209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanP6_exact : (q11EdgeS002G003082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G003082F00AtanP6 = N3.frac (209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab379b7027f02f12
  have hBridge2 : q11EdgeS002G003082F00AtanP5 = N3.frac (272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c4466d1f4f8f98b8
  have hBridge3 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27765515415 : Int) * (27765515415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (770923846260602622225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F00AtanDown ^ 2) = (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanDown) := pow_two q11EdgeS002G003082F00AtanDown
  have hBridge10 : (q11EdgeS002G003082F00AtanDown ^ 2) = N3.frac (770923846260602622225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272306117123863164239786273531713155624047926459998996752119560427112417485384839436693271640072744140625 : Int) * (770923846260602622225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F00AtanP5 * (q11EdgeS002G003082F00AtanDown ^ 2)) = N3.frac (209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F00AtanP5 * (q11EdgeS002G003082F00AtanDown ^ 2)) = q11EdgeS002G003082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F00AtanDown ^ 2) 5 q11EdgeS002G003082F00AtanP5 q11EdgeS002G003082F00AtanP6 q11EdgeS002G003082F00AtanP5_exact hBridge19
def q11EdgeS002G003082F00AtanSeries : QI := ⟨((1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Rat) / (91 * 2 ^ 507)), ((1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Rat) / (91 * 2 ^ 507))⟩
def q11EdgeS002G003082F00AtanShifted : QI := ⟨((1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Rat) / (91 * 2 ^ 507)), ((1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Rat) / (91 * 2 ^ 507))⟩
def q11EdgeS002G003082F00AtanPositive : QI := ⟨((5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS002G003082F00AtanValue : QI := ⟨((835812469451 : Rat) / 549755813888), ((208953117363 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2d368521423277ea : q11EdgeS002G003082F00AtanSeries.lo = N3.frac (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_067a31d151f09175 : q11EdgeS002G003082F00AtanSeries.hi = N3.frac (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanSeries_exact : atser q11EdgeS002G003082F00AtanRatio = q11EdgeS002G003082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082F00AtanRatio q11EdgeS002G003082F00AtanDown q11EdgeS002G003082F00AtanUp q11EdgeS002G003082F00AtanH0 q11EdgeS002G003082F00AtanP6 q11EdgeS002G003082F00AtanSeries
    q11EdgeS002G003082F00AtanDown_exact q11EdgeS002G003082F00AtanUp_exact q11EdgeS002G003082F00AtanH0_exact q11EdgeS002G003082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F00AtanDown = N3.frac (27765515415) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G003082F00AtanUp = N3.frac (55531030831) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082F00AtanH0 = N3.frac (17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5558c0b8c6443af
  have hBridge7 : q11EdgeS002G003082F00AtanP6 = N3.frac (209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab379b7027f02f12
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (27765515415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27765515415 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (27765515415 : Int) * (17637112872153194039384494703599661029679684133807560268153246587511998779270777904589639736007824614092348982177378043 : Int) * (((7 * 2 ^ 429 : Nat) : Int) : Int) = (489703529327864433342016304804782244308346042329564737268950501707860548603303966368925041339421784883197541898205550317199032845 : Int) * 549755813888 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanH0) = N3.frac (489703529327864433342016304804782244308346042329564737268950501707860548603303966368925041339421784883197541898205550317199032845) (((7 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27765515415 : Int) * (209927279173418737123852415932050460458413117607023987636835220300770523336210366190178280265550466105081773356548379150390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5828739105918566403862157018746338652415917383356032441005317731075964902069166150136189862311331760101082987966780312493435501708984375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanP6) = N3.frac (5828739105918566403862157018746338652415917383356032441005317731075964902069166150136189862311331760101082987966780312493435501708984375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5828739105918566403862157018746338652415917383356032441005317731075964902069166150136189862311331760101082987966780312493435501708984375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5828739105918566403862157018746338652415917383356032441005317731075964902069166150136189862311331760101082987966780312493435501708984375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanP6) / (13 : Rat)) = N3.frac (5828739105918566403862157018746338652415917383356032441005317731075964902069166150136189862311331760101082987966780312493435501708984375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((489703529327864433342016304804782244308346042329564737268950501707860548603303966368925041339421784883197541898205550317199032845 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5828739105918566403862157018746338652415917383356032441005317731075964902069166150136189862311331760101082987966780312493435501708984375 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanH0) - ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanP6) / (13 : Rat))) = N3.frac (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((489703529327864433342016304804782244308346042329564737268950501707860548603303966368925041339421784883197541898205550317199032845 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5828739105918566403862157018746338652415917383356032441005317731075964902069166150136189862311331760101082987966780312493435501708984375 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1924049531822811634262652295692509097679145002865585365384285512636655282031834917204561619369403017689450305771202896793723429782791861201537095770030465 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanH0) + ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanP6) / (13 : Rat))) = N3.frac (1924049531822811634262652295692509097679145002865585365384285512636655282031834917204561619369403017689450305771202896793723429782791861201537095770030465) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55531030831 : Int) * 549755813888 - (27765515415 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G003082F00AtanUp - q11EdgeS002G003082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((1924049531822811634262652295692509097679145002865585365384285512636655282031834917204561619369403017689450305771202896793723429782791861201537095770030465 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 507 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Int) * ((91 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanH0) + ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F00AtanUp - q11EdgeS002G003082F00AtanDown)) = N3.frac (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082F00AtanSeries.lo = N3.frac (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d368521423277ea
  have hBridge52 : q11EdgeS002G003082F00AtanSeries.hi = N3.frac (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_067a31d151f09175
  have hInt53 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanH0) - ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanP6) / (13 : Rat))) = q11EdgeS002G003082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanH0) + ((q11EdgeS002G003082F00AtanDown * q11EdgeS002G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F00AtanUp - q11EdgeS002G003082F00AtanDown)) = q11EdgeS002G003082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_909a197c52d26156 : q11EdgeS002G003082F00AtanShifted.lo = N3.frac (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d97301616b2005b : q11EdgeS002G003082F00AtanShifted.hi = N3.frac (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanShifted_exact : atanS q11EdgeS002G003082F00AtanReduced = q11EdgeS002G003082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082F00AtanReduced q11EdgeS002G003082F00AtanRatio q11EdgeS002G003082F00AtanIndex q11EdgeS002G003082F00AtanSeries q11EdgeS002G003082F00AtanShifted
    q11EdgeS002G003082F00AtanIndex_exact q11EdgeS002G003082F00AtanRatio_exact q11EdgeS002G003082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F00AtanSeries.lo = N3.frac (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d368521423277ea
  have hBridge5 : q11EdgeS002G003082F00AtanSeries.hi = N3.frac (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_067a31d151f09175
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt8 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt9 : ((0 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Int) * 1) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Int) * 1 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082F00AtanSeries.lo) = N3.frac (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt13 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt14 : ((0 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Int) * 1) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Int) * 1 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082F00AtanSeries.hi) = N3.frac (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082F00AtanShifted.lo = N3.frac (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_909a197c52d26156
  have hBridge17 : q11EdgeS002G003082F00AtanShifted.hi = N3.frac (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d97301616b2005b
  have hInt18 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt19 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt20 : (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082F00AtanSeries.lo) = q11EdgeS002G003082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt23 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt24 : (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082F00AtanSeries.hi) = q11EdgeS002G003082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b1ff0a6afb7a3bc8 : q11EdgeS002G003082F00AtanPositive.lo = N3.frac (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bdd908048e40422 : q11EdgeS002G003082F00AtanPositive.hi = N3.frac (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F00AtanPositive_exact : atanP q11EdgeS002G003082F00AtanMagnitude = q11EdgeS002G003082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082F00AtanMagnitude q11EdgeS002G003082F00AtanReduced q11EdgeS002G003082F00AtanShifted q11EdgeS002G003082F00AtanPositive
    q11EdgeS002G003082F00AtanReduced_exact q11EdgeS002G003082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F00AtanMagnitude = N3.frac (1211599445952302276783) (61192046075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt7 : (1 : Int) * 61192046075000000000 < (1211599445952302276783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150407399877302276782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082F00AtanShifted.lo = N3.frac (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_909a197c52d26156
  have hBridge24 : q11EdgeS002G003082F00AtanShifted.hi = N3.frac (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d97301616b2005b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((91 * 2 ^ 507 : Nat) : Int) - (1924049531857489260981250353926850570812833739904540740260080480254841717984704647213423761878063644566742513946928513338162883235365807220435439759638913 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679 : Int) * 100000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F00AtanShifted.hi) = N3.frac (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((91 * 2 ^ 507 : Nat) : Int) - (1924049531822811552660304812832579443608946740416844231561442145652201107957386682141052990401076915782792233412558255378561598247867486293440071844249215 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953 : Int) * 200000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F00AtanShifted.lo) = N3.frac (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082F00AtanPositive.lo = N3.frac (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1ff0a6afb7a3bc8
  have hBridge46 : q11EdgeS002G003082F00AtanPositive.hi = N3.frac (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0bdd908048e40422
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F00AtanShifted.hi) = q11EdgeS002G003082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F00AtanShifted.lo) = q11EdgeS002G003082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082F00AtanValue_exact : atanI q11EdgeS002G003082F00AtanArgument = q11EdgeS002G003082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082F00AtanArgument q11EdgeS002G003082F00AtanMagnitude q11EdgeS002G003082F00AtanPositive q11EdgeS002G003082F00AtanValue
    q11EdgeS002G003082F00AtanMagnitude_exact q11EdgeS002G003082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F00AtanArgument = N3.frac (1211599445952302276783) (61192046075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt7 : (0 : Int) * 61192046075000000000 ≤ (1211599445952302276783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211599445952302276783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F00AtanPositive.lo = N3.frac (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1ff0a6afb7a3bc8
  have hBridge10 : q11EdgeS002G003082F00AtanPositive.hi = N3.frac (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0bdd908048e40422
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1671624938902 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2599657974519757327437652143330688728653291926013214635925178655979259200021361502031484057733441780522019975893942762467876869220189250592978175654230159012133972475904 rfl
  have hInt13 : (5528257908322108661031179894047345824639931360992300308625890084548873767843918716540167230726726475309585569916064781948571786704583795633600656037688181437610028441679 : Int) * 1099511627776 < ((1671624938902 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1036554736888310423675632309932391384282675190562943760595567370592373801355901492284648491114913667484946433476271671880740932851045744131788621350569840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS002G003082F00AtanPositive.lo) = N3.frac (1671624938902) 1099511627776 := root129_rdn_cert (1671624938902 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1671624938904 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2599666551136359532471347327989205180123427288643990867851586011564800046165025664994609544801924942281991991642302887596355262187562975648153042436445729395861018902527 rfl
  have hInt17 : (5528257908325415785027112264242557466877924140479045750379633787185991983725917241620875696663348615703829948073816906360352041590361022984080943678891304844156225707953 : Int) * 1099511627776 ≤ (1671624938904 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1036546160271708218641937125273874932812539827932167528669160015006832955212237329321523004046430505724974417727911546752262539883672019076613754568354270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS002G003082F00AtanPositive.hi) = N3.frac (1671624938904) 1099511627776 := root129_rup_cert (1671624938904 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082F00AtanValue.lo = N3.frac (835812469451) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G003082F00AtanValue.hi = N3.frac (208953117363) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671624938902 : Int) * 549755813888 = (835812469451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082F00AtanPositive.lo) = q11EdgeS002G003082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671624938904 : Int) * 137438953472 = (208953117363 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082F00AtanPositive.hi) = q11EdgeS002G003082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082F00 : EV := ⟨⟨((450118641163 : Rat) / 1099511627776), ((450118641167 : Rat) / 1099511627776)⟩, ⟨((2341034947655 : Rat) / 2199023255552), ((2341034947657 : Rat) / 2199023255552)⟩, ⟨((835812469451 : Rat) / 549755813888), ((208953117363 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G003082F00AtU_exact : edge q11EdgeS002G003082F00U q11EdgeS002G003082Y = q11EdgeS002G003082F00 := by
  refine q11Edge082_exact q11EdgeS002G003082F00U q11EdgeS002G003082Y q11EdgeS002G003082F00LogArgument q11EdgeS002G003082F00AtanArgument q11EdgeS002G003082F00LogValue q11EdgeS002G003082F00AtanValue q11EdgeS002G003082F00
    q11EdgeS002G003082F00LogArgument_exact q11EdgeS002G003082F00AtanArgument_exact q11EdgeS002G003082F00LogValue_exact q11EdgeS002G003082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F00U = N3.frac (3634798337856906830349) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (3634798337856906830349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634798337856906830349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082F00LogValue.lo = N3.frac (2341034947655) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082F00LogValue.hi = N3.frac (2341034947657) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2341034947655 : Int) * (2199023255552 : Int) = (2341034947655 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.lo) = N3.frac (2341034947655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2341034947657 : Int) * (2199023255552 : Int) = (2341034947657 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.hi) = N3.frac (2341034947657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082F00AtanValue.lo = N3.frac (835812469451) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G003082F00AtanValue.hi = N3.frac (208953117363) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2341034947655 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (142011692103 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.lo) - (1 : Rat)) = N3.frac (142011692103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3634798337856906830349 : Int) * (142011692103 : Int) * (2760084348938792638086916341760000 : Int) = (516183862412231221663479844033947 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.lo) - (1 : Rat))) = N3.frac (516183862412231221663479844033947) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (835812469451 : Int) * (2156315897608431748505403392 : Int) = (479485079444110518326484375 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082F00AtanValue.lo) = N3.frac (479485079444110518326484375) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((516183862412231221663479844033947 : Int) * 2156315897608431748505403392 + (479485079444110518326484375 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (1129924764100692685121379844033947 : Int) * 2760084348938792638086916341760000 * 2156315897608431748505403392 := rfl
  have hBridge57 : ((q11EdgeS002G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F00AtanValue.lo)) = N3.frac (1129924764100692685121379844033947) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2341034947657 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (142011692105 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.hi) - (1 : Rat)) = N3.frac (142011692105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3634798337856906830349 : Int) * (142011692105 : Int) * (552016869787758527617383268352000 : Int) = (103236772483900163667838731538929 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.hi) - (1 : Rat))) = N3.frac (103236772483900163667838731538929) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539078974402107937126350848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (208953117363 : Int) * (539078974402107937126350848 : Int) = (119871269861171048439609375 : Int) * 251028209180621401 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082F00AtanValue.hi) = N3.frac (119871269861171048439609375) (539078974402107937126350848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539078974402107937126350848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((103236772483900163667838731538929 : Int) * 539078974402107937126350848 + (119871269861171048439609375 : Int) * 552016869787758527617383268352000) * (552016869787758527617383268352000 : Int) = (225984952821739317269998731538929 : Int) * 552016869787758527617383268352000 * 539078974402107937126350848 := rfl
  have hBridge77 : ((q11EdgeS002G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F00AtanValue.hi)) = N3.frac (225984952821739317269998731538929) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (450118641163 : Int) * 2760084348938792638086916341760000 ≤ (1129924764100692685121379844033947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1172539673433744811091956305231872 rfl
  have hInt80 : (1129924764100692685121379844033947 : Int) * 1099511627776 < ((450118641163 : Int)+1) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1587544675505047826994960036528127 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F00AtanValue.lo))) = N3.frac (450118641163) 1099511627776 := root129_rdn_cert (450118641163 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552016869787758527617383268352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((450118641167 : Int)-1) * 552016869787758527617383268352000 < (225984952821739317269998731538929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338533819009773492596882123259903 rfl
  have hInt84 : (225984952821739317269998731538929 : Int) * 1099511627776 ≤ (450118641167 : Int) * 552016869787758527617383268352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213483050777985035020501145092096 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F00AtanValue.hi))) = N3.frac (450118641167) 1099511627776 := root129_rup_cert (450118641167 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082F00.g.lo = N3.frac (450118641163) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (450118641163 : Int) * 1099511627776 = (450118641163 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F00AtanValue.lo))) = q11EdgeS002G003082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082F00.g.hi = N3.frac (450118641167) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (450118641167 : Int) * 1099511627776 = (450118641167 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F00AtanValue.hi))) = q11EdgeS002G003082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082F00.l.lo = N3.frac (2341034947655) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2341034947655 : Int) * 2199023255552 = (2341034947655 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.lo) = q11EdgeS002G003082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082F00.l.hi = N3.frac (2341034947657) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2341034947657 : Int) * 2199023255552 = (2341034947657 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F00LogValue.hi) = q11EdgeS002G003082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082F00.a.lo = N3.frac (835812469451) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835812469451 : Int) * 549755813888 = (835812469451 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G003082F00AtanValue.lo = q11EdgeS002G003082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082F00.a.hi = N3.frac (208953117363) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208953117363 : Int) * 137438953472 = (208953117363 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G003082F00AtanValue.hi = q11EdgeS002G003082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082F00_exact : edge (q11EdgeS002G003082X + frequencyEdge 0) q11EdgeS002G003082Y = q11EdgeS002G003082F00 := by
  rw [q11EdgeS002G003082F00U_exact]
  exact q11EdgeS002G003082F00AtU_exact

end Li2Lean.P0.Q11Data
end
