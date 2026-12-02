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
def q11EdgeS002G003082F04U : Rat := ((8655362521469334850349 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082F04LogArgument : Rat := ((74949000576581606294390656941410118225421801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082F04AtanArgument : Rat := ((8655362521469334850349 : Rat) / 183576138225000000000)
theorem q11EdgeS002G003082F04U_exact : q11EdgeS002G003082X + frequencyEdge 4 = q11EdgeS002G003082F04U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 2 + (9 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (8655362521469334850349 : Int) * 1255141045903107005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G003082X + frequencyEdge 4) = N3.frac (8655362521469334850349) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082F04U = N3.frac (8655362521469334850349) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8655362521469334850349 : Int) * 1255141045903107005000 = (8655362521469334850349 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X + frequencyEdge 4) = q11EdgeS002G003082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082F04LogArgument_exact : q11EdgeS002G003082F04U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082F04LogArgument := by
  have hBridge1 : q11EdgeS002G003082F04U = N3.frac (8655362521469334850349) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8655362521469334850349 : Int) * (8655362521469334850349 : Int) * (1575379045110745365820642712480070025000000 : Int) = (74915300378056001988240031941410118225421801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082F04U * q11EdgeS002G003082F04U) = N3.frac (74915300378056001988240031941410118225421801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04U ^ 2) = (q11EdgeS002G003082F04U * q11EdgeS002G003082F04U) := pow_two q11EdgeS002G003082F04U
  have hBridge8 : (q11EdgeS002G003082F04U ^ 2) = N3.frac (74915300378056001988240031941410118225421801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74915300378056001988240031941410118225421801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (74949000576581606294390656941410118225421801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082F04U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (74949000576581606294390656941410118225421801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082F04LogArgument = N3.frac (74949000576581606294390656941410118225421801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74949000576581606294390656941410118225421801 : Int) * 1575379045110745365820642712480070025000000 = (74949000576581606294390656941410118225421801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082F04U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082F04AtanArgument_exact : q11EdgeS002G003082F04U / q11EdgeS002G003082Y = q11EdgeS002G003082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G003082F04U = N3.frac (8655362521469334850349) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8655362521469334850349 : Int) * 251028209180621401 * (183576138225000000000 : Int) = (8655362521469334850349 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082F04U / q11EdgeS002G003082Y) = N3.frac (8655362521469334850349) (183576138225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082F04AtanArgument = N3.frac (8655362521469334850349) (183576138225000000000) := rfl
  have hInt10 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8655362521469334850349 : Int) * 183576138225000000000 = (8655362521469334850349 : Int) * 183576138225000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082F04U / q11EdgeS002G003082Y) = q11EdgeS002G003082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082F04LogK : Int := 6
def q11EdgeS002G003082F04LogDown : Rat := ((817336011529 : Rat) / 1099511627776)
def q11EdgeS002G003082F04LogUp : Rat := ((408668005765 : Rat) / 549755813888)
def q11EdgeS002G003082F04LogY : Rat := ((-282175616247 : Rat) / 1916847639305)
theorem q11EdgeS002G003082F04LogK_exact : logRed q11EdgeS002G003082F04LogArgument = q11EdgeS002G003082F04LogK := by
  have hBridge1 : q11EdgeS002G003082F04LogArgument = N3.frac (74949000576581606294390656941410118225421801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-331276397587497749925681671400143292181799 : Int) * 74949000576581606294390656941410118225421801 + (15760546638506188080332058422781102816215694 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082F04LogArgument.num = (74949000576581606294390656941410118225421801 : Int) ∧ q11EdgeS002G003082F04LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (-331276397587497749925681671400143292181799) (15760546638506188080332058422781102816215694) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74949000576581606294390656941410118225421801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74949000576581606294390656941410118225421801 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74949000576581606294390656941410118225421801 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50412129443543851706260566799362240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74949000576581606294390656941410118225421801 : Int) * 1 * (50412129443543851706260566799362240800000000 : Int) = (74949000576581606294390656941410118225421801 : Int) * 1575379045110745365820642712480070025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082F04LogArgument / pow2z (5 : Int)) = N3.frac (74949000576581606294390656941410118225421801) (50412129443543851706260566799362240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50412129443543851706260566799362240800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50412129443543851706260566799362240799999999 rfl
  have hInt41 : (4 : Int) * 50412129443543851706260566799362240800000000 < (74949000576581606294390656941410118225421801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23198483955569412058129703626781391476265402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G003082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G003082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74949000576581606294390656941410118225421801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G003082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G003082F04LogDown_exact : rdn (q11EdgeS002G003082F04LogArgument / pow2z q11EdgeS002G003082F04LogK) = q11EdgeS002G003082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogArgument = N3.frac (74949000576581606294390656941410118225421801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100824258887087703412521133598724481600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74949000576581606294390656941410118225421801 : Int) * 1 * (100824258887087703412521133598724481600000000 : Int) = (74949000576581606294390656941410118225421801 : Int) * 1575379045110745365820642712480070025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F04LogArgument / pow2z q11EdgeS002G003082F04LogK) = N3.frac (74949000576581606294390656941410118225421801) (100824258887087703412521133598724481600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100824258887087703412521133598724481600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817336011529 : Int) * 100824258887087703412521133598724481600000000 ≤ (74949000576581606294390656941410118225421801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2008616835732777692610398117980555307544576 rfl
  have hInt18 : (74949000576581606294390656941410118225421801 : Int) * 1099511627776 < ((817336011529 : Int)+1) * 100824258887087703412521133598724481600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98815642051354925719910735480743926292455423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082F04LogArgument / pow2z q11EdgeS002G003082F04LogK)) = N3.frac (817336011529) 1099511627776 := root129_rdn_cert (817336011529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F04LogDown = N3.frac (817336011529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817336011529 : Int) * 1099511627776 = (817336011529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082F04LogArgument / pow2z q11EdgeS002G003082F04LogK)) = q11EdgeS002G003082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F04LogUp_exact : rup (q11EdgeS002G003082F04LogArgument / pow2z q11EdgeS002G003082F04LogK) = q11EdgeS002G003082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogArgument = N3.frac (74949000576581606294390656941410118225421801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100824258887087703412521133598724481600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74949000576581606294390656941410118225421801 : Int) * 1 * (100824258887087703412521133598724481600000000 : Int) = (74949000576581606294390656941410118225421801 : Int) * 1575379045110745365820642712480070025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F04LogArgument / pow2z q11EdgeS002G003082F04LogK) = N3.frac (74949000576581606294390656941410118225421801) (100824258887087703412521133598724481600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100824258887087703412521133598724481600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817336011530 : Int)-1) * 100824258887087703412521133598724481600000000 < (74949000576581606294390656941410118225421801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2008616835732777692610398117980555307544575 rfl
  have hInt18 : (74949000576581606294390656941410118225421801 : Int) * 1099511627776 ≤ (817336011530 : Int) * 100824258887087703412521133598724481600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98815642051354925719910735480743926292455424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082F04LogArgument / pow2z q11EdgeS002G003082F04LogK)) = N3.frac (817336011530) 1099511627776 := root129_rup_cert (817336011530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082F04LogUp = N3.frac (408668005765) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817336011530 : Int) * 549755813888 = (408668005765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082F04LogArgument / pow2z q11EdgeS002G003082F04LogK)) = q11EdgeS002G003082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082F04LogY_exact : logCoordinate q11EdgeS002G003082F04LogDown = q11EdgeS002G003082F04LogY := by
  have hBridge1 : q11EdgeS002G003082F04LogDown = N3.frac (817336011529) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817336011529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282175616247 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082F04LogDown - (1 : Rat)) = N3.frac (-282175616247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817336011529 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916847639305 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082F04LogDown + (1 : Rat)) = N3.frac (1916847639305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282175616247 : Int) * 1099511627776 * (1916847639305 : Int) = (-282175616247 : Int) * 1099511627776 * (1916847639305 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082F04LogDown - (1 : Rat)) / (q11EdgeS002G003082F04LogDown + (1 : Rat))) = N3.frac (-282175616247) (1916847639305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082F04LogDown = ((q11EdgeS002G003082F04LogDown - (1 : Rat)) / (q11EdgeS002G003082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082F04LogDown = N3.frac (-282175616247) (1916847639305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt23 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282175616247 : Int) * 1916847639305 = (-282175616247 : Int) * 1916847639305 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082F04LogDown = q11EdgeS002G003082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082F04LogH0 : Rat := ((7420541077377085170556294770185722140272418152934307259066876270605673588305336869568606705884414950689209735900184763331524 : Rat) / 7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875)
def q11EdgeS002G003082F04LogH1 : Rat := ((2031381809740332897158570490825376277864993269193058465341978210727311825513114154792624772402339883 : Rat) / 6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625)
def q11EdgeS002G003082F04LogH2 : Rat := ((110849215329633617665003785775952157504857902781242321197759538052350172704 : Rat) / 545655140802338550578993280705463288241800488048688385450370160731137046875)
def q11EdgeS002G003082F04LogH3 : Rat := ((151053066839232065584157837289751948540908992265367 : Rat) / 1039539754689957231019819310993306052048012452598125)
def q11EdgeS002G003082F04LogH4 : Rat := ((41133961301040033082998356 : Rat) / 363756182358605986707419475)
def q11EdgeS002G003082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F04LogP1 : Rat := ((79623078404374210365009 : Rat) / 3674304872309151380883025)
def q11EdgeS002G003082F04LogP2 : Rat := ((6339834614589122749681542163728552169011570081 : Rat) / 13500516294674769234023627415497481195428733150625)
def q11EdgeS002G003082F04LogP3 : Rat := ((504797148588195274768695586194909749958211388890164549022755193695729 : Rat) / 49605012800212595507181207336860298931072771640789853222760923702830640625)
def q11EdgeS002G003082F04LogP4 : Rat := ((40193502940342410596998862587205801669983505540156981637633507691033113782216245244774346561 : Rat) / 182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625)
def q11EdgeS002G003082F04LogP5 : Rat := ((3200330435965329118977496731100855727621486912147014708768472617706445171925687586311908937180387237420431273884049 : Rat) / 669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625)
def q11EdgeS002G003082F04LogP6 : Rat := ((254820161222772498686601464442978526272500476385167097031599172213005344551509632910720799815119363331713803991354295862572144825432841441 : Rat) / 2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625)
theorem q11EdgeS002G003082F04LogH6_exact : hsum (q11EdgeS002G003082F04LogY ^ 2) 6 0 = q11EdgeS002G003082F04LogH6 := by
  have hBridge1 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt2 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge6 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge8 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082F04LogH5_exact : hsum (q11EdgeS002G003082F04LogY ^ 2) 5 1 = q11EdgeS002G003082F04LogH5 := by
  have hBridge1 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt2 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge6 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge8 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79623078404374210365009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3674304872309151380883025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH6)) = q11EdgeS002G003082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 5 0 q11EdgeS002G003082F04LogH6 q11EdgeS002G003082F04LogH5 q11EdgeS002G003082F04LogH6_exact hBridge32
theorem q11EdgeS002G003082F04LogH4_exact : hsum (q11EdgeS002G003082F04LogY ^ 2) 4 2 = q11EdgeS002G003082F04LogH4 := by
  have hBridge1 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt2 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge6 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge8 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogH4 = N3.frac (41133961301040033082998356) (363756182358605986707419475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40417353595400665189713275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79623078404374210365009 : Int) * (1 : Int) * (40417353595400665189713275 : Int) = (79623078404374210365009 : Int) * 3674304872309151380883025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH5) = N3.frac (79623078404374210365009) (40417353595400665189713275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40417353595400665189713275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363756182358605986707419475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40417353595400665189713275 + (79623078404374210365009 : Int) * 9) * (363756182358605986707419475 : Int) = (41133961301040033082998356 : Int) * 9 * 40417353595400665189713275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH5)) = N3.frac (41133961301040033082998356) (363756182358605986707419475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363756182358605986707419475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363756182358605986707419475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41133961301040033082998356 : Int) * 363756182358605986707419475 = (41133961301040033082998356 : Int) * 363756182358605986707419475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH5)) = q11EdgeS002G003082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 4 1 q11EdgeS002G003082F04LogH5 q11EdgeS002G003082F04LogH4 q11EdgeS002G003082F04LogH5_exact hBridge32
theorem q11EdgeS002G003082F04LogH3_exact : hsum (q11EdgeS002G003082F04LogY ^ 2) 3 3 = q11EdgeS002G003082F04LogH3 := by
  have hBridge1 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt2 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge6 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge8 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogH3 = N3.frac (151053066839232065584157837289751948540908992265367) (1039539754689957231019819310993306052048012452598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F04LogH4 = N3.frac (41133961301040033082998356) (363756182358605986707419475) := rfl
  have hInt19 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363756182358605986707419475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148505679241422461574259901570472293149716064656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79623078404374210365009 : Int) * (41133961301040033082998356 : Int) * (148505679241422461574259901570472293149716064656875 : Int) = (363912513972800572842562245611379341598989658356 : Int) * 3674304872309151380883025 * 363756182358605986707419475 := rfl
  have hBridge23 : ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH4) = N3.frac (363912513972800572842562245611379341598989658356) (148505679241422461574259901570472293149716064656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148505679241422461574259901570472293149716064656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1039539754689957231019819310993306052048012452598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148505679241422461574259901570472293149716064656875 + (363912513972800572842562245611379341598989658356 : Int) * 7) * (1039539754689957231019819310993306052048012452598125 : Int) = (151053066839232065584157837289751948540908992265367 : Int) * 7 * 148505679241422461574259901570472293149716064656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH4)) = N3.frac (151053066839232065584157837289751948540908992265367) (1039539754689957231019819310993306052048012452598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1039539754689957231019819310993306052048012452598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1039539754689957231019819310993306052048012452598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151053066839232065584157837289751948540908992265367 : Int) * 1039539754689957231019819310993306052048012452598125 = (151053066839232065584157837289751948540908992265367 : Int) * 1039539754689957231019819310993306052048012452598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH4)) = q11EdgeS002G003082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 3 2 q11EdgeS002G003082F04LogH4 q11EdgeS002G003082F04LogH3 q11EdgeS002G003082F04LogH4_exact hBridge32
theorem q11EdgeS002G003082F04LogH2_exact : hsum (q11EdgeS002G003082F04LogY ^ 2) 2 4 = q11EdgeS002G003082F04LogH2 := by
  have hBridge1 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt2 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge6 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge8 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogH2 = N3.frac (110849215329633617665003785775952157504857902781242321197759538052350172704) (545655140802338550578993280705463288241800488048688385450370160731137046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F04LogH3 = N3.frac (151053066839232065584157837289751948540908992265367) (1039539754689957231019819310993306052048012452598125) := rfl
  have hInt19 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1039539754689957231019819310993306052048012452598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (545655140802338550578993280705463288241800488048688385450370160731137046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79623078404374210365009 : Int) * (151053066839232065584157837289751948540908992265367 : Int) * (545655140802338550578993280705463288241800488048688385450370160731137046875 : Int) = (1718187169165907549205129634859499856497805171504644107685505906122763329 : Int) * 3674304872309151380883025 * 1039539754689957231019819310993306052048012452598125 := rfl
  have hBridge23 : ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH3) = N3.frac (1718187169165907549205129634859499856497805171504644107685505906122763329) (545655140802338550578993280705463288241800488048688385450370160731137046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (545655140802338550578993280705463288241800488048688385450370160731137046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (545655140802338550578993280705463288241800488048688385450370160731137046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 545655140802338550578993280705463288241800488048688385450370160731137046875 + (1718187169165907549205129634859499856497805171504644107685505906122763329 : Int) * 5) * (545655140802338550578993280705463288241800488048688385450370160731137046875 : Int) = (110849215329633617665003785775952157504857902781242321197759538052350172704 : Int) * 5 * 545655140802338550578993280705463288241800488048688385450370160731137046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH3)) = N3.frac (110849215329633617665003785775952157504857902781242321197759538052350172704) (545655140802338550578993280705463288241800488048688385450370160731137046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545655140802338550578993280705463288241800488048688385450370160731137046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545655140802338550578993280705463288241800488048688385450370160731137046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110849215329633617665003785775952157504857902781242321197759538052350172704 : Int) * 545655140802338550578993280705463288241800488048688385450370160731137046875 = (110849215329633617665003785775952157504857902781242321197759538052350172704 : Int) * 545655140802338550578993280705463288241800488048688385450370160731137046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH3)) = q11EdgeS002G003082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 2 3 q11EdgeS002G003082F04LogH3 q11EdgeS002G003082F04LogH2 q11EdgeS002G003082F04LogH3_exact hBridge32
theorem q11EdgeS002G003082F04LogH1_exact : hsum (q11EdgeS002G003082F04LogY ^ 2) 1 5 = q11EdgeS002G003082F04LogH1 := by
  have hBridge1 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt2 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge6 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge8 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogH1 = N3.frac (2031381809740332897158570490825376277864993269193058465341978210727311825513114154792624772402339883) (6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F04LogH2 = N3.frac (110849215329633617665003785775952157504857902781242321197759538052350172704) (545655140802338550578993280705463288241800488048688385450370160731137046875) := rfl
  have hInt19 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545655140802338550578993280705463288241800488048688385450370160731137046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2004903342450568565650777832997027927369824738083505622534750393288986851695670813190143228316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79623078404374210365009 : Int) * (110849215329633617665003785775952157504857902781242321197759538052350172704 : Int) * (2004903342450568565650777832997027927369824738083505622534750393288986851695670813190143228316796875 : Int) = (8826155763254777169264219276116116831722843703184280935742605812774991272481113867493848028514336 : Int) * 3674304872309151380883025 * 545655140802338550578993280705463288241800488048688385450370160731137046875 := rfl
  have hBridge23 : ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH2) = N3.frac (8826155763254777169264219276116116831722843703184280935742605812774991272481113867493848028514336) (2004903342450568565650777832997027927369824738083505622534750393288986851695670813190143228316796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2004903342450568565650777832997027927369824738083505622534750393288986851695670813190143228316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2004903342450568565650777832997027927369824738083505622534750393288986851695670813190143228316796875 + (8826155763254777169264219276116116831722843703184280935742605812774991272481113867493848028514336 : Int) * 3) * (6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625 : Int) = (2031381809740332897158570490825376277864993269193058465341978210727311825513114154792624772402339883 : Int) * 3 * 2004903342450568565650777832997027927369824738083505622534750393288986851695670813190143228316796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH2)) = N3.frac (2031381809740332897158570490825376277864993269193058465341978210727311825513114154792624772402339883) (6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2031381809740332897158570490825376277864993269193058465341978210727311825513114154792624772402339883 : Int) * 6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625 = (2031381809740332897158570490825376277864993269193058465341978210727311825513114154792624772402339883 : Int) * 6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH2)) = q11EdgeS002G003082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 1 4 q11EdgeS002G003082F04LogH2 q11EdgeS002G003082F04LogH1 q11EdgeS002G003082F04LogH2_exact hBridge32
theorem q11EdgeS002G003082F04LogH0_exact : hsum (q11EdgeS002G003082F04LogY ^ 2) 0 6 = q11EdgeS002G003082F04LogH0 := by
  have hBridge1 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt2 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge6 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge8 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082F04LogH0 = N3.frac (7420541077377085170556294770185722140272418152934307259066876270605673588305336869568606705884414950689209735900184763331524) (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082F04LogH1 = N3.frac (2031381809740332897158570490825376277864993269193058465341978210727311825513114154792624772402339883) (6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625) := rfl
  have hInt19 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79623078404374210365009 : Int) * (2031381809740332897158570490825376277864993269193058465341978210727311825513114154792624772402339883 : Int) * (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 : Int) = (53914957702058033760004299992168192389190156380836933645656103449468360796411149318281993060175132193315680629807702784649 : Int) * 3674304872309151380883025 * 6014710027351705696952333498991083782109474214250516867604251179866960555087012439570429684950390625 := rfl
  have hBridge23 : ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH1) = N3.frac (53914957702058033760004299992168192389190156380836933645656103449468360796411149318281993060175132193315680629807702784649) (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 + (53914957702058033760004299992168192389190156380836933645656103449468360796411149318281993060175132193315680629807702784649 : Int) * 1) * (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 : Int) = (7420541077377085170556294770185722140272418152934307259066876270605673588305336869568606705884414950689209735900184763331524 : Int) * 1 * 7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH1)) = N3.frac (7420541077377085170556294770185722140272418152934307259066876270605673588305336869568606705884414950689209735900184763331524) (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7420541077377085170556294770185722140272418152934307259066876270605673588305336869568606705884414950689209735900184763331524 : Int) * 7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 = (7420541077377085170556294770185722140272418152934307259066876270605673588305336869568606705884414950689209735900184763331524 : Int) * 7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082F04LogY ^ 2) * q11EdgeS002G003082F04LogH1)) = q11EdgeS002G003082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 0 5 q11EdgeS002G003082F04LogH1 q11EdgeS002G003082F04LogH0 q11EdgeS002G003082F04LogH1_exact hBridge32
theorem q11EdgeS002G003082F04LogP0_exact : (q11EdgeS002G003082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F04LogP0 := by
  have hBridge1 : q11EdgeS002G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082F04LogP1_exact : (q11EdgeS002G003082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F04LogP1 := by
  have hBridge1 : q11EdgeS002G003082F04LogP1 = N3.frac (79623078404374210365009) (3674304872309151380883025) := rfl
  have hBridge2 : q11EdgeS002G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt4 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge8 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge10 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79623078404374210365009 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1 * 3674304872309151380883025 := rfl
  have hBridge15 : (q11EdgeS002G003082F04LogP0 * (q11EdgeS002G003082F04LogY ^ 2)) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79623078404374210365009 : Int) * 3674304872309151380883025 = (79623078404374210365009 : Int) * 3674304872309151380883025 := rfl
  have hBridge19 : (q11EdgeS002G003082F04LogP0 * (q11EdgeS002G003082F04LogY ^ 2)) = q11EdgeS002G003082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 0 q11EdgeS002G003082F04LogP0 q11EdgeS002G003082F04LogP1 q11EdgeS002G003082F04LogP0_exact hBridge19
theorem q11EdgeS002G003082F04LogP2_exact : (q11EdgeS002G003082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F04LogP2 := by
  have hBridge1 : q11EdgeS002G003082F04LogP2 = N3.frac (6339834614589122749681542163728552169011570081) (13500516294674769234023627415497481195428733150625) := rfl
  have hBridge2 : q11EdgeS002G003082F04LogP1 = N3.frac (79623078404374210365009) (3674304872309151380883025) := rfl
  have hBridge3 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt4 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge8 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge10 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge9.trans hBridge8
  have hInt11 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13500516294674769234023627415497481195428733150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79623078404374210365009 : Int) * (79623078404374210365009 : Int) * (13500516294674769234023627415497481195428733150625 : Int) = (6339834614589122749681542163728552169011570081 : Int) * 3674304872309151380883025 * 3674304872309151380883025 := rfl
  have hBridge15 : (q11EdgeS002G003082F04LogP1 * (q11EdgeS002G003082F04LogY ^ 2)) = N3.frac (6339834614589122749681542163728552169011570081) (13500516294674769234023627415497481195428733150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13500516294674769234023627415497481195428733150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13500516294674769234023627415497481195428733150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6339834614589122749681542163728552169011570081 : Int) * 13500516294674769234023627415497481195428733150625 = (6339834614589122749681542163728552169011570081 : Int) * 13500516294674769234023627415497481195428733150625 := rfl
  have hBridge19 : (q11EdgeS002G003082F04LogP1 * (q11EdgeS002G003082F04LogY ^ 2)) = q11EdgeS002G003082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 1 q11EdgeS002G003082F04LogP1 q11EdgeS002G003082F04LogP2 q11EdgeS002G003082F04LogP1_exact hBridge19
theorem q11EdgeS002G003082F04LogP3_exact : (q11EdgeS002G003082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F04LogP3 := by
  have hBridge1 : q11EdgeS002G003082F04LogP3 = N3.frac (504797148588195274768695586194909749958211388890164549022755193695729) (49605012800212595507181207336860298931072771640789853222760923702830640625) := rfl
  have hBridge2 : q11EdgeS002G003082F04LogP2 = N3.frac (6339834614589122749681542163728552169011570081) (13500516294674769234023627415497481195428733150625) := rfl
  have hBridge3 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt4 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge8 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge10 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge9.trans hBridge8
  have hInt11 : (13500516294674769234023627415497481195428733150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49605012800212595507181207336860298931072771640789853222760923702830640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6339834614589122749681542163728552169011570081 : Int) * (79623078404374210365009 : Int) * (49605012800212595507181207336860298931072771640789853222760923702830640625 : Int) = (504797148588195274768695586194909749958211388890164549022755193695729 : Int) * 13500516294674769234023627415497481195428733150625 * 3674304872309151380883025 := rfl
  have hBridge15 : (q11EdgeS002G003082F04LogP2 * (q11EdgeS002G003082F04LogY ^ 2)) = N3.frac (504797148588195274768695586194909749958211388890164549022755193695729) (49605012800212595507181207336860298931072771640789853222760923702830640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49605012800212595507181207336860298931072771640789853222760923702830640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49605012800212595507181207336860298931072771640789853222760923702830640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (504797148588195274768695586194909749958211388890164549022755193695729 : Int) * 49605012800212595507181207336860298931072771640789853222760923702830640625 = (504797148588195274768695586194909749958211388890164549022755193695729 : Int) * 49605012800212595507181207336860298931072771640789853222760923702830640625 := rfl
  have hBridge19 : (q11EdgeS002G003082F04LogP2 * (q11EdgeS002G003082F04LogY ^ 2)) = q11EdgeS002G003082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 2 q11EdgeS002G003082F04LogP2 q11EdgeS002G003082F04LogP3 q11EdgeS002G003082F04LogP2_exact hBridge19
theorem q11EdgeS002G003082F04LogP4_exact : (q11EdgeS002G003082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F04LogP4 := by
  have hBridge1 : q11EdgeS002G003082F04LogP4 = N3.frac (40193502940342410596998862587205801669983505540156981637633507691033113782216245244774346561) (182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625) := rfl
  have hBridge2 : q11EdgeS002G003082F04LogP3 = N3.frac (504797148588195274768695586194909749958211388890164549022755193695729) (49605012800212595507181207336860298931072771640789853222760923702830640625) := rfl
  have hBridge3 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt4 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge8 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge10 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge9.trans hBridge8
  have hInt11 : (49605012800212595507181207336860298931072771640789853222760923702830640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (504797148588195274768695586194909749958211388890164549022755193695729 : Int) * (79623078404374210365009 : Int) * (182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625 : Int) = (40193502940342410596998862587205801669983505540156981637633507691033113782216245244774346561 : Int) * 49605012800212595507181207336860298931072771640789853222760923702830640625 * 3674304872309151380883025 := rfl
  have hBridge15 : (q11EdgeS002G003082F04LogP3 * (q11EdgeS002G003082F04LogY ^ 2)) = N3.frac (40193502940342410596998862587205801669983505540156981637633507691033113782216245244774346561) (182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40193502940342410596998862587205801669983505540156981637633507691033113782216245244774346561 : Int) * 182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625 = (40193502940342410596998862587205801669983505540156981637633507691033113782216245244774346561 : Int) * 182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625 := rfl
  have hBridge19 : (q11EdgeS002G003082F04LogP3 * (q11EdgeS002G003082F04LogY ^ 2)) = q11EdgeS002G003082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 3 q11EdgeS002G003082F04LogP3 q11EdgeS002G003082F04LogP4 q11EdgeS002G003082F04LogP3_exact hBridge19
theorem q11EdgeS002G003082F04LogP5_exact : (q11EdgeS002G003082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F04LogP5 := by
  have hBridge1 : q11EdgeS002G003082F04LogP5 = N3.frac (3200330435965329118977496731100855727621486912147014708768472617706445171925687586311908937180387237420431273884049) (669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625) := rfl
  have hBridge2 : q11EdgeS002G003082F04LogP4 = N3.frac (40193502940342410596998862587205801669983505540156981637633507691033113782216245244774346561) (182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625) := rfl
  have hBridge3 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt4 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge8 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge10 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge9.trans hBridge8
  have hInt11 : (182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40193502940342410596998862587205801669983505540156981637633507691033113782216245244774346561 : Int) * (79623078404374210365009 : Int) * (669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625 : Int) = (3200330435965329118977496731100855727621486912147014708768472617706445171925687586311908937180387237420431273884049 : Int) * 182263940222778960513707075727002538851802248916682329321340944844453350154151892108194838937890625 * 3674304872309151380883025 := rfl
  have hBridge15 : (q11EdgeS002G003082F04LogP4 * (q11EdgeS002G003082F04LogY ^ 2)) = N3.frac (3200330435965329118977496731100855727621486912147014708768472617706445171925687586311908937180387237420431273884049) (669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3200330435965329118977496731100855727621486912147014708768472617706445171925687586311908937180387237420431273884049 : Int) * 669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625 = (3200330435965329118977496731100855727621486912147014708768472617706445171925687586311908937180387237420431273884049 : Int) * 669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625 := rfl
  have hBridge19 : (q11EdgeS002G003082F04LogP4 * (q11EdgeS002G003082F04LogY ^ 2)) = q11EdgeS002G003082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 4 q11EdgeS002G003082F04LogP4 q11EdgeS002G003082F04LogP5 q11EdgeS002G003082F04LogP4_exact hBridge19
theorem q11EdgeS002G003082F04LogP6_exact : (q11EdgeS002G003082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F04LogP6 := by
  have hBridge1 : q11EdgeS002G003082F04LogP6 = N3.frac (254820161222772498686601464442978526272500476385167097031599172213005344551509632910720799815119363331713803991354295862572144825432841441) (2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625) := rfl
  have hBridge2 : q11EdgeS002G003082F04LogP5 = N3.frac (3200330435965329118977496731100855727621486912147014708768472617706445171925687586311908937180387237420431273884049) (669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625) := rfl
  have hBridge3 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hInt4 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge8 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge10 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge9.trans hBridge8
  have hInt11 : (669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3200330435965329118977496731100855727621486912147014708768472617706445171925687586311908937180387237420431273884049 : Int) * (79623078404374210365009 : Int) * (2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625 : Int) = (254820161222772498686601464442978526272500476385167097031599172213005344551509632910720799815119363331713803991354295862572144825432841441 : Int) * 669693283606820648799662770017595813443929817868497302311020015196018657046265974568211337529476347135990368660943369140625 * 3674304872309151380883025 := rfl
  have hBridge15 : (q11EdgeS002G003082F04LogP5 * (q11EdgeS002G003082F04LogY ^ 2)) = N3.frac (254820161222772498686601464442978526272500476385167097031599172213005344551509632910720799815119363331713803991354295862572144825432841441) (2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (254820161222772498686601464442978526272500476385167097031599172213005344551509632910720799815119363331713803991354295862572144825432841441 : Int) * 2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625 = (254820161222772498686601464442978526272500476385167097031599172213005344551509632910720799815119363331713803991354295862572144825432841441 : Int) * 2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625 := rfl
  have hBridge19 : (q11EdgeS002G003082F04LogP5 * (q11EdgeS002G003082F04LogY ^ 2)) = q11EdgeS002G003082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04LogY ^ 2) 5 q11EdgeS002G003082F04LogP5 q11EdgeS002G003082F04LogP6 q11EdgeS002G003082F04LogP5_exact hBridge19
def q11EdgeS002G003082F04LogPositive : QI := ⟨((2123328467709 : Rat) / 549755813888), ((4246656935489 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082F04LogPositive_exact : logPos q11EdgeS002G003082F04LogArgument q11EdgeS002G003082F04LogK = q11EdgeS002G003082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082F04LogArgument q11EdgeS002G003082F04LogK q11EdgeS002G003082F04LogDown q11EdgeS002G003082F04LogUp q11EdgeS002G003082F04LogY q11EdgeS002G003082F04LogH0 q11EdgeS002G003082F04LogP6 q11EdgeS002G003082F04LogPositive
    q11EdgeS002G003082F04LogDown_exact q11EdgeS002G003082F04LogUp_exact q11EdgeS002G003082F04LogY_exact q11EdgeS002G003082F04LogH0_exact q11EdgeS002G003082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F04LogDown = N3.frac (817336011529) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082F04LogUp = N3.frac (408668005765) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082F04LogY = N3.frac (-282175616247) (1916847639305) := rfl
  have hBridge7 : q11EdgeS002G003082F04LogH0 = N3.frac (7420541077377085170556294770185722140272418152934307259066876270605673588305336869568606705884414950689209735900184763331524) (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875) := rfl
  have hBridge8 : q11EdgeS002G003082F04LogP6 = N3.frac (254820161222772498686601464442978526272500476385167097031599172213005344551509632910720799815119363331713803991354295862572144825432841441) (2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817336011529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817336011528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916847639305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916847639304 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282175616247 : Int) * 1 < (0 : Int) * 1916847639305 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282175616246 rfl
  have hBridge16 : q11EdgeS002G003082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082F04LogY) = N3.frac (282175616247) (1916847639305) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282175616247) (1916847639305))
  have hInt18 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282175616247 : Int) * (7420541077377085170556294770185722140272418152934307259066876270605673588305336869568606705884414950689209735900184763331524 : Int) * (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 : Int) = (-2093895751395056318398327576582139387572081368761107642135241289843457076714590203569451458278111469863787874601066754874232633461670428 : Int) * 1916847639305 * 7366626119675027136796290470193553947883227996553470325421220167156205227508925720250324712824239818495894055270377060546875 := rfl
  have hBridge22 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0) = N3.frac (-2093895751395056318398327576582139387572081368761107642135241289843457076714590203569451458278111469863787874601066754874232633461670428) (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2093895751395056318398327576582139387572081368761107642135241289843457076714590203569451458278111469863787874601066754874232633461670428 : Int) * (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 : Int) = (-4187791502790112636796655153164278775144162737522215284270482579686914153429180407138902916556222939727575749202133509748465266923340856 : Int) * 1 * 14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) = N3.frac (-4187791502790112636796655153164278775144162737522215284270482579686914153429180407138902916556222939727575749202133509748465266923340856) (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4716705126885433495304309786143360135737110014387215349472439951133879355739877586304359433488380645083477557784662791096360329427006163088250992537818603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282175616247 : Int) * (254820161222772498686601464442978526272500476385167097031599172213005344551509632910720799815119363331713803991354295862572144825432841441 : Int) * (4716705126885433495304309786143360135737110014387215349472439951133879355739877586304359433488380645083477557784662791096360329427006163088250992537818603515625 : Int) = (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927 : Int) * 1916847639305 * 2460657294909255445709937760578491715355719016123493292183758428083304243866650787013871238333277837212510877832396658917490180583503151347900390625 := rfl
  have hBridge32 : ((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) = N3.frac (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927) (4716705126885433495304309786143360135737110014387215349472439951133879355739877586304359433488380645083477557784662791096360329427006163088250992537818603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916847639305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282175616247 : Int) * (-282175616247 : Int) * (3674304872309151380883025 : Int) = (79623078404374210365009 : Int) * 1916847639305 * 1916847639305 := rfl
  have hBridge37 : (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) = N3.frac (79623078404374210365009) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082F04LogY ^ 2) = (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogY) := pow_two q11EdgeS002G003082F04LogY
  have hBridge39 : (q11EdgeS002G003082F04LogY ^ 2) = N3.frac (79623078404374210365009) (3674304872309151380883025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3674304872309151380883025 - (79623078404374210365009 : Int) * 1) * (3674304872309151380883025 : Int) = (3594681793904777170518016 : Int) * 1 * 3674304872309151380883025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2)) = N3.frac (3594681793904777170518016) (3674304872309151380883025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4716705126885433495304309786143360135737110014387215349472439951133879355739877586304359433488380645083477557784662791096360329427006163088250992537818603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3674304872309151380883025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4614492981954659320362369986287894771812877599476172069550416637887362183781868320840012798049153528932403093205619231116107916271083868133493257011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3594681793904777170518016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927 : Int) * 3674304872309151380883025 * (4614492981954659320362369986287894771812877599476172069550416637887362183781868320840012798049153528932403093205619231116107916271083868133493257011200000000000 : Int) = (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927 : Int) * 4716705126885433495304309786143360135737110014387215349472439951133879355739877586304359433488380645083477557784662791096360329427006163088250992537818603515625 * (3594681793904777170518016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))) = N3.frac (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927) (4614492981954659320362369986287894771812877599476172069550416637887362183781868320840012798049153528932403093205619231116107916271083868133493257011200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4614492981954659320362369986287894771812877599476172069550416637887362183781868320840012798049153528932403093205619231116107916271083868133493257011200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927 : Int) * (2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000 : Int) = (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927 : Int) * 1 * 4614492981954659320362369986287894771812877599476172069550416637887362183781868320840012798049153528932403093205619231116107916271083868133493257011200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2)))) = N3.frac (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927) (2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G003082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G003082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G003082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408668005765 : Int) * 1099511627776 - (817336011529 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G003082F04LogUp - q11EdgeS002G003082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817336011529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817336011529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817336011529 : Int) = (1 : Int) * 1099511627776 * (817336011529 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082F04LogUp - q11EdgeS002G003082F04LogDown) / q11EdgeS002G003082F04LogDown) = N3.frac (1) (817336011529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5075942280150125252398606984916684248994165359423789276505458301676098402160055152924014077854068881825643402526181154227718707898192254946842582712320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4187791502790112636796655153164278775144162737522215284270482579686914153429180407138902916556222939727575749202133509748465266923340856 : Int) * 2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000 - (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927 : Int) * 14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875) * (5075942280150125252398606984916684248994165359423789276505458301676098402160055152924014077854068881825643402526181154227718707898192254946842582712320000000000 : Int) = (-1505377787333063353508029224405976461332419428723656959207218750196663246209016426285422718144887422627602905655557857375538536620619997258177771233439997568409 : Int) * 14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 * 2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) = N3.frac (-1505377787333063353508029224405976461332419428723656959207218750196663246209016426285422718144887422627602905655557857375538536620619997258177771233439997568409) (5075942280150125252398606984916684248994165359423789276505458301676098402160055152924014077854068881825643402526181154227718707898192254946842582712320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5075942280150125252398606984916684248994165359423789276505458301676098402160055152924014077854068881825643402526181154227718707898192254946842582712320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1505377787333063353508029224405976461332419428723656959207218750196663246209016426285422718144887422627602905655557857375538536620619997258177771233439997568409 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 5075942280150125252398606984916684248994165359423789276505458301676098402160055152924014077854068881825643402526181154227718707898192254946842582712320000000000) * (247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 : Int) = (957269174496748673946398099156625787551055819624923240800687183978043483509665912995223645434332824698903716585056289999646209948302687102531658643520726130929669188843 : Int) * 5075942280150125252398606984916684248994165359423789276505458301676098402160055152924014077854068881825643402526181154227718707898192254946842582712320000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) + ((q11EdgeS002G003082F04LogK : Rat) * L2.lo)) = N3.frac (957269174496748673946398099156625787551055819624923240800687183978043483509665912995223645434332824698903716585056289999646209948302687102531658643520726130929669188843) (247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4187791502790112636796655153164278775144162737522215284270482579686914153429180407138902916556222939727575749202133509748465266923340856 : Int) * 2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000 + (71904036025195722866775766351290124243130701773585596534959540851099861846726794500739394020792030015988637719896966695132057388613044272126414491927 : Int) * 14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875) * (25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000 : Int) = (-7526888935083427974985840218960815446933714410269409357017210627214206332320885170799124111708170444680589867926039257039959415810194723741401882180418869019651 : Int) * 14120699887141628180929782688471582351428128586996604269489036007166029485532584712678431759436846155465036195680405462006502396044921875 * 2307246490977329660181184993143947385906438799738086034775208318943681091890934160420006399024576764466201546602809615558053958135541934066746628505600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) = N3.frac (-7526888935083427974985840218960815446933714410269409357017210627214206332320885170799124111708170444680589867926039257039959415810194723741401882180418869019651) (25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817336011529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7526888935083427974985840218960815446933714410269409357017210627214206332320885170799124111708170444680589867926039257039959415810194723741401882180418869019651 : Int) * 817336011529 + (1 : Int) * 25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000) * (25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000 : Int) = (-7526888935052376227549345276774685328523795740227935006335286476839545529616836777438466623588719093143259183195105158028424773671397822196258289630018869019651 : Int) * 25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000 * 817336011529 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) + ((q11EdgeS002G003082F04LogUp - q11EdgeS002G003082F04LogDown) / q11EdgeS002G003082F04LogDown)) = N3.frac (-7526888935052376227549345276774685328523795740227935006335286476839545529616836777438466623588719093143259183195105158028424773671397822196258289630018869019651) (25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7526888935052376227549345276774685328523795740227935006335286476839545529616836777438466623588719093143259183195105158028424773671397822196258289630018869019651 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000) * (247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 : Int) = (957269174512500046408732856125958802548226323657519435304306639397247432530402330017088195426525399645998206501250686438162198341930495683795937235064934006621068382997 : Int) * 25379711400750626261993034924583421244970826797118946382527291508380492010800275764620070389270344409128217012630905771138593539490961274734212913561600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) + ((q11EdgeS002G003082F04LogUp - q11EdgeS002G003082F04LogDown) / q11EdgeS002G003082F04LogDown)) + ((q11EdgeS002G003082F04LogK : Rat) * L2.hi)) = N3.frac (957269174512500046408732856125958802548226323657519435304306639397247432530402330017088195426525399645998206501250686438162198341930495683795937235064934006621068382997) (247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246656935418 : Int) * 247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 ≤ (957269174496748673946398099156625787551055819624923240800687183978043483509665912995223645434332824698903716585056289999646209948302687102531658643520726130929669188843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151957350611834860848282461022177163287810806500329145948977725545895917058166827380385288956244576521904495026740223728473254911461529325642106499979069997960468103168 rfl
  have hInt115 : (957269174496748673946398099156625787551055819624923240800687183978043483509665912995223645434332824698903716585056289999646209948302687102531658643520726130929669188843 : Int) * 1099511627776 < ((4246656935418 : Int)+1) * 247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95891393536120473741493270663207809807607423940285564817890355590632325234804615633482585938973630598488249237233465442802072622629889372934191484020930002039531896831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) + ((q11EdgeS002G003082F04LogK : Rat) * L2.lo))) = N3.frac (4246656935418) 1099511627776 := root129_rdn_cert (4246656935418 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246656935489 : Int)-1) * 247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 < (957269174512500046408732856125958802548226323657519435304306639397247432530402330017088195426525399645998206501250686438162198341930495683795937235064934006621068382997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121362436022711324336685075601989969702748657635031143899810483906138014502411360915020217631709767529731047911153482218435566610690350656421878485948459405239671324671 rfl
  have hInt119 : (957269174512500046408732856125958802548226323657519435304306639397247432530402330017088195426525399645998206501250686438162198341930495683795937235064934006621068382997 : Int) * 1099511627776 ≤ (4246656935489 : Int) * 247848744147955334589775731685384973095418230440614710766868081136528242292971443013867874895218207120392744263973689171275327534091418698576297984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126486308125244010253090656083395003392669572805583566867057597230390227790560082098847657263508439590661696352820206952839760923401068042154419498051540594760328675328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) + ((q11EdgeS002G003082F04LogUp - q11EdgeS002G003082F04LogDown) / q11EdgeS002G003082F04LogDown)) + ((q11EdgeS002G003082F04LogK : Rat) * L2.hi))) = N3.frac (4246656935489) 1099511627776 := root129_rup_cert (4246656935489 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082F04LogPositive.lo = N3.frac (2123328467709) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G003082F04LogPositive.hi = N3.frac (4246656935489) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246656935418 : Int) * 549755813888 = (2123328467709 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) + ((q11EdgeS002G003082F04LogK : Rat) * L2.lo))) = q11EdgeS002G003082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246656935489 : Int) * 1099511627776 = (4246656935489 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082F04LogY * q11EdgeS002G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082F04LogY) * q11EdgeS002G003082F04LogP6) / ((1 : Rat) - (q11EdgeS002G003082F04LogY ^ 2))))) + ((q11EdgeS002G003082F04LogUp - q11EdgeS002G003082F04LogDown) / q11EdgeS002G003082F04LogDown)) + ((q11EdgeS002G003082F04LogK : Rat) * L2.hi))) = q11EdgeS002G003082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082F04LogValue : QI := ⟨((2123328467709 : Rat) / 549755813888), ((4246656935489 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082F04LogValue_exact : logI q11EdgeS002G003082F04LogArgument = q11EdgeS002G003082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082F04LogArgument q11EdgeS002G003082F04LogK q11EdgeS002G003082F04LogPositive q11EdgeS002G003082F04LogValue q11EdgeS002G003082F04LogK_exact q11EdgeS002G003082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F04LogArgument = N3.frac (74949000576581606294390656941410118225421801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (74949000576581606294390656941410118225421801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74949000576581606294390656941410118225421800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F04LogPositive.lo = N3.frac (2123328467709) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G003082F04LogPositive.hi = N3.frac (4246656935489) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082F04LogValue.lo = N3.frac (2123328467709) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G003082F04LogValue.hi = N3.frac (4246656935489) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2123328467709 : Int) * 549755813888 = (2123328467709 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G003082F04LogPositive.lo = q11EdgeS002G003082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4246656935489 : Int) * 1099511627776 = (4246656935489 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082F04LogPositive.hi = q11EdgeS002G003082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082F04AtanMagnitude : Rat := ((8655362521469334850349 : Rat) / 183576138225000000000)
def q11EdgeS002G003082F04AtanReduced : Rat := ((183576138225000000000 : Rat) / 8655362521469334850349)
def q11EdgeS002G003082F04AtanRatio : Rat := ((183576138225000000000 : Rat) / 8655362521469334850349)
def q11EdgeS002G003082F04AtanDown : Rat := ((23320120683 : Rat) / 1099511627776)
def q11EdgeS002G003082F04AtanUp : Rat := ((5830030171 : Rat) / 274877906944)
def q11EdgeS002G003082F04AtanIndex : Nat := 0
theorem q11EdgeS002G003082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082F04AtanArgument = q11EdgeS002G003082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082F04AtanArgument = N3.frac (8655362521469334850349) (183576138225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (0 : Int) * 183576138225000000000 ≤ (8655362521469334850349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8655362521469334850349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082F04AtanMagnitude = N3.frac (8655362521469334850349) (183576138225000000000) := rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8655362521469334850349 : Int) * 183576138225000000000 = (8655362521469334850349 : Int) * 183576138225000000000 := rfl
  have hBridge11 : q11EdgeS002G003082F04AtanArgument = q11EdgeS002G003082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082F04AtanMagnitude = q11EdgeS002G003082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G003082F04AtanMagnitude = N3.frac (8655362521469334850349) (183576138225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (1 : Int) * 183576138225000000000 < (8655362521469334850349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8471786383244334850348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183576138225000000000 * (8655362521469334850349 : Int) = (183576138225000000000 : Int) * 1 * (8655362521469334850349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082F04AtanMagnitude) = N3.frac (183576138225000000000) (8655362521469334850349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082F04AtanReduced = N3.frac (183576138225000000000) (8655362521469334850349) := rfl
  have hInt14 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183576138225000000000 : Int) * 8655362521469334850349 = (183576138225000000000 : Int) * 8655362521469334850349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082F04AtanMagnitude) = q11EdgeS002G003082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082F04AtanIndex_exact : atIdx q11EdgeS002G003082F04AtanReduced = q11EdgeS002G003082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G003082F04AtanReduced = N3.frac (183576138225000000000) (8655362521469334850349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8655362521469334850349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8655362521469334850348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (183576138225000000000 : Int) * 8 < (1 : Int) * 8655362521469334850349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7186753415669334850348 rfl
  have hBridge13 : q11EdgeS002G003082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082F04AtanIndex]
theorem q11EdgeS002G003082F04AtanRatio_exact : (q11EdgeS002G003082F04AtanReduced - (q11EdgeS002G003082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082F04AtanReduced * ((q11EdgeS002G003082F04AtanIndex : Rat) / 4)) = q11EdgeS002G003082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G003082F04AtanReduced = N3.frac (183576138225000000000) (8655362521469334850349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183576138225000000000 : Int) * 1 - (0 : Int) * 8655362521469334850349) * (8655362521469334850349 : Int) = (183576138225000000000 : Int) * 8655362521469334850349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082F04AtanReduced - ((q11EdgeS002G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (183576138225000000000) (8655362521469334850349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183576138225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8655362521469334850349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082F04AtanReduced * ((q11EdgeS002G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082F04AtanReduced * ((q11EdgeS002G003082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (183576138225000000000 : Int) * 1 * (8655362521469334850349 : Int) = (183576138225000000000 : Int) * 8655362521469334850349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F04AtanReduced - ((q11EdgeS002G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F04AtanReduced * ((q11EdgeS002G003082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (183576138225000000000) (8655362521469334850349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082F04AtanRatio = N3.frac (183576138225000000000) (8655362521469334850349) := rfl
  have hInt35 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8655362521469334850349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (183576138225000000000 : Int) * 8655362521469334850349 = (183576138225000000000 : Int) * 8655362521469334850349 := rfl
  have hBridge38 : ((q11EdgeS002G003082F04AtanReduced - ((q11EdgeS002G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082F04AtanReduced * ((q11EdgeS002G003082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082F04AtanDown_exact : rdn q11EdgeS002G003082F04AtanRatio = q11EdgeS002G003082F04AtanDown := by
  have hBridge1 : q11EdgeS002G003082F04AtanRatio = N3.frac (183576138225000000000) (8655362521469334850349) := rfl
  have hInt2 : 0 < (8655362521469334850349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23320120683 : Int) * 8655362521469334850349 ≤ (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4821658143723575331633 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 < ((23320120683 : Int)+1) * 8655362521469334850349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3833704377745759518715 rfl
  have hBridge5 : (rdn q11EdgeS002G003082F04AtanRatio) = N3.frac (23320120683) 1099511627776 := root129_rdn_cert (23320120683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23320120683 : Int) * 1099511627776 = (23320120683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082F04AtanRatio) = q11EdgeS002G003082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082F04AtanUp_exact : rup q11EdgeS002G003082F04AtanRatio = q11EdgeS002G003082F04AtanUp := by
  have hBridge1 : q11EdgeS002G003082F04AtanRatio = N3.frac (183576138225000000000) (8655362521469334850349) := rfl
  have hInt2 : 0 < (8655362521469334850349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23320120684 : Int)-1) * 8655362521469334850349 < (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4821658143723575331632 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 ≤ (23320120684 : Int) * 8655362521469334850349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3833704377745759518716 rfl
  have hBridge5 : (rup q11EdgeS002G003082F04AtanRatio) = N3.frac (23320120684) 1099511627776 := root129_rup_cert (23320120684 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082F04AtanUp = N3.frac (5830030171) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23320120684 : Int) * 274877906944 = (5830030171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082F04AtanRatio) = q11EdgeS002G003082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082F04AtanH0 : Rat := ((994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G003082F04AtanH1 : Rat := ((822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G003082F04AtanH2 : Rat := ((136003524971521301278034121215021383741503224491650561682135694618600542757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G003082F04AtanH3 : Rat := ((16070895250172711491832804119413176111131566789591 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G003082F04AtanH4 : Rat := ((13293289563502893762289535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G003082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082F04AtanP1 : Rat := ((543828028669684386489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G003082F04AtanP2 : Rat := ((295748924766755063021882604891148325747121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G003082F04AtanP3 : Rat := ((160836554737083203119411919668600331284868297262048249443048169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G003082F04AtanP4 : Rat := ((87467426500691746308461264371439674112536997393586677476565844448064881002839788641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G003082F04AtanP5 : Rat := ((47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G003082F04AtanP6 : Rat := ((25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G003082F04AtanH6_exact : hsum (-q11EdgeS002G003082F04AtanDown ^ 2) 6 0 = q11EdgeS002G003082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge8 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (-543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082F04AtanH5_exact : hsum (-q11EdgeS002G003082F04AtanDown ^ 2) 5 1 = q11EdgeS002G003082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge8 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (-543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-543828028669684386489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH6)) = q11EdgeS002G003082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F04AtanDown ^ 2) 5 0 q11EdgeS002G003082F04AtanH6 q11EdgeS002G003082F04AtanH5 q11EdgeS002G003082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ac803c880d8b0585 : q11EdgeS002G003082F04AtanH4 = N3.frac (13293289563502893762289535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanH4_exact : hsum (-q11EdgeS002G003082F04AtanDown ^ 2) 4 2 = q11EdgeS002G003082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge8 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (-543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F04AtanH4 = N3.frac (13293289563502893762289535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac803c880d8b0585
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-543828028669684386489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-543828028669684386489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH5) = N3.frac (-543828028669684386489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-543828028669684386489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293289563502893762289535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH5)) = N3.frac (13293289563502893762289535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293289563502893762289535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293289563502893762289535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH5)) = q11EdgeS002G003082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F04AtanDown ^ 2) 4 1 q11EdgeS002G003082F04AtanH5 q11EdgeS002G003082F04AtanH4 q11EdgeS002G003082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eec3628d7e02b82a : q11EdgeS002G003082F04AtanH3 = N3.frac (16070895250172711491832804119413176111131566789591) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanH3_exact : hsum (-q11EdgeS002G003082F04AtanDown ^ 2) 3 3 = q11EdgeS002G003082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge8 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (-543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F04AtanH3 = N3.frac (16070895250172711491832804119413176111131566789591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eec3628d7e02b82a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F04AtanH4 = N3.frac (13293289563502893762289535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac803c880d8b0585
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-543828028669684386489 : Int) * (13293289563502893762289535 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-803251495317229772532720066562443583384454735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH4) = N3.frac (-803251495317229772532720066562443583384454735) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-803251495317229772532720066562443583384454735 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070895250172711491832804119413176111131566789591 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH4)) = N3.frac (16070895250172711491832804119413176111131566789591) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070895250172711491832804119413176111131566789591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070895250172711491832804119413176111131566789591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH4)) = q11EdgeS002G003082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F04AtanDown ^ 2) 3 2 q11EdgeS002G003082F04AtanH4 q11EdgeS002G003082F04AtanH3 q11EdgeS002G003082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f58b1632cc34c1e5 : q11EdgeS002G003082F04AtanH2 = N3.frac (136003524971521301278034121215021383741503224491650561682135694618600542757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanH2_exact : hsum (-q11EdgeS002G003082F04AtanDown ^ 2) 2 4 = q11EdgeS002G003082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge8 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (-543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F04AtanH2 = N3.frac (136003524971521301278034121215021383741503224491650561682135694618600542757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f58b1632cc34c1e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F04AtanH3 = N3.frac (16070895250172711491832804119413176111131566789591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eec3628d7e02b82a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-543828028669684386489 : Int) * (16070895250172711491832804119413176111131566789591 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-8739803282858419975957268436668395442607113554419618645596576186235999 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH3) = N3.frac (-8739803282858419975957268436668395442607113554419618645596576186235999) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-8739803282858419975957268436668395442607113554419618645596576186235999 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136003524971521301278034121215021383741503224491650561682135694618600542757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH3)) = N3.frac (136003524971521301278034121215021383741503224491650561682135694618600542757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136003524971521301278034121215021383741503224491650561682135694618600542757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136003524971521301278034121215021383741503224491650561682135694618600542757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH3)) = q11EdgeS002G003082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F04AtanDown ^ 2) 2 3 q11EdgeS002G003082F04AtanH3 q11EdgeS002G003082F04AtanH2 q11EdgeS002G003082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c31a3535394dd611 : q11EdgeS002G003082F04AtanH1 = N3.frac (822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanH1_exact : hsum (-q11EdgeS002G003082F04AtanDown ^ 2) 1 5 = q11EdgeS002G003082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge8 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (-543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F04AtanH1 = N3.frac (822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c31a3535394dd611
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F04AtanH2 = N3.frac (136003524971521301278034121215021383741503224491650561682135694618600542757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f58b1632cc34c1e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-543828028669684386489 : Int) * (136003524971521301278034121215021383741503224491650561682135694618600542757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-73962528877390622614921809700453255175862814952880053684994462935917039769174356519983957610173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH2) = N3.frac (-73962528877390622614921809700453255175862814952880053684994462935917039769174356519983957610173) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-73962528877390622614921809700453255175862814952880053684994462935917039769174356519983957610173 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH2)) = N3.frac (822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH2)) = q11EdgeS002G003082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F04AtanDown ^ 2) 1 4 q11EdgeS002G003082F04AtanH2 q11EdgeS002G003082F04AtanH1 q11EdgeS002G003082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16ee4a5079bc2b86 : q11EdgeS002G003082F04AtanH0 = N3.frac (994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanH0_exact : hsum (-q11EdgeS002G003082F04AtanDown ^ 2) 0 6 = q11EdgeS002G003082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge8 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (-543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082F04AtanH0 = N3.frac (994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16ee4a5079bc2b86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082F04AtanH1 = N3.frac (822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c31a3535394dd611
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-543828028669684386489 : Int) * (822133121242918209854238591446176204356513652662452676268556035622746843306239088689280451597751241 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-149033011543196944647390358376637866194862621120660374364219429724373415418798084170302877728728581668894549213707794283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH1) = N3.frac (-149033011543196944647390358376637866194862621120660374364219429724373415418798084170302877728728581668894549213707794283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-149033011543196944647390358376637866194862621120660374364219429724373415418798084170302877728728581668894549213707794283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH1)) = N3.frac (994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082F04AtanDown ^ 2)) * q11EdgeS002G003082F04AtanH1)) = q11EdgeS002G003082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082F04AtanDown ^ 2) 0 5 q11EdgeS002G003082F04AtanH1 q11EdgeS002G003082F04AtanH0 q11EdgeS002G003082F04AtanH1_exact hBridge33
theorem q11EdgeS002G003082F04AtanP0_exact : (q11EdgeS002G003082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_48f5c547d0dd63ef : q11EdgeS002G003082F04AtanP1 = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanP1_exact : (q11EdgeS002G003082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G003082F04AtanP1 = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48f5c547d0dd63ef
  have hBridge2 : q11EdgeS002G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge10 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (543828028669684386489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F04AtanP0 * (q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (543828028669684386489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (543828028669684386489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F04AtanP0 * (q11EdgeS002G003082F04AtanDown ^ 2)) = q11EdgeS002G003082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04AtanDown ^ 2) 0 q11EdgeS002G003082F04AtanP0 q11EdgeS002G003082F04AtanP1 q11EdgeS002G003082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08d4b70eb3b8be8c : q11EdgeS002G003082F04AtanP2 = N3.frac (295748924766755063021882604891148325747121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanP2_exact : (q11EdgeS002G003082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G003082F04AtanP2 = N3.frac (295748924766755063021882604891148325747121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08d4b70eb3b8be8c
  have hBridge2 : q11EdgeS002G003082F04AtanP1 = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48f5c547d0dd63ef
  have hBridge3 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge10 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (543828028669684386489 : Int) * (543828028669684386489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (295748924766755063021882604891148325747121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F04AtanP1 * (q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (295748924766755063021882604891148325747121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295748924766755063021882604891148325747121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (295748924766755063021882604891148325747121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F04AtanP1 * (q11EdgeS002G003082F04AtanDown ^ 2)) = q11EdgeS002G003082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04AtanDown ^ 2) 1 q11EdgeS002G003082F04AtanP1 q11EdgeS002G003082F04AtanP2 q11EdgeS002G003082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_88808a5c64e2eef2 : q11EdgeS002G003082F04AtanP3 = N3.frac (160836554737083203119411919668600331284868297262048249443048169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanP3_exact : (q11EdgeS002G003082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G003082F04AtanP3 = N3.frac (160836554737083203119411919668600331284868297262048249443048169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88808a5c64e2eef2
  have hBridge2 : q11EdgeS002G003082F04AtanP2 = N3.frac (295748924766755063021882604891148325747121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08d4b70eb3b8be8c
  have hBridge3 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge10 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (295748924766755063021882604891148325747121 : Int) * (543828028669684386489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (160836554737083203119411919668600331284868297262048249443048169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F04AtanP2 * (q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (160836554737083203119411919668600331284868297262048249443048169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160836554737083203119411919668600331284868297262048249443048169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (160836554737083203119411919668600331284868297262048249443048169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F04AtanP2 * (q11EdgeS002G003082F04AtanDown ^ 2)) = q11EdgeS002G003082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04AtanDown ^ 2) 2 q11EdgeS002G003082F04AtanP2 q11EdgeS002G003082F04AtanP3 q11EdgeS002G003082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e2ff1d0471779109 : q11EdgeS002G003082F04AtanP4 = N3.frac (87467426500691746308461264371439674112536997393586677476565844448064881002839788641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanP4_exact : (q11EdgeS002G003082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G003082F04AtanP4 = N3.frac (87467426500691746308461264371439674112536997393586677476565844448064881002839788641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2ff1d0471779109
  have hBridge2 : q11EdgeS002G003082F04AtanP3 = N3.frac (160836554737083203119411919668600331284868297262048249443048169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88808a5c64e2eef2
  have hBridge3 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge10 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160836554737083203119411919668600331284868297262048249443048169 : Int) * (543828028669684386489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (87467426500691746308461264371439674112536997393586677476565844448064881002839788641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F04AtanP3 * (q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (87467426500691746308461264371439674112536997393586677476565844448064881002839788641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87467426500691746308461264371439674112536997393586677476565844448064881002839788641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (87467426500691746308461264371439674112536997393586677476565844448064881002839788641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F04AtanP3 * (q11EdgeS002G003082F04AtanDown ^ 2)) = q11EdgeS002G003082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04AtanDown ^ 2) 3 q11EdgeS002G003082F04AtanP3 q11EdgeS002G003082F04AtanP4 q11EdgeS002G003082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da3b55725cfd6758 : q11EdgeS002G003082F04AtanP5 = N3.frac (47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanP5_exact : (q11EdgeS002G003082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G003082F04AtanP5 = N3.frac (47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da3b55725cfd6758
  have hBridge2 : q11EdgeS002G003082F04AtanP4 = N3.frac (87467426500691746308461264371439674112536997393586677476565844448064881002839788641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2ff1d0471779109
  have hBridge3 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge10 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87467426500691746308461264371439674112536997393586677476565844448064881002839788641 : Int) * (543828028669684386489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F04AtanP4 * (q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F04AtanP4 * (q11EdgeS002G003082F04AtanDown ^ 2)) = q11EdgeS002G003082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04AtanDown ^ 2) 4 q11EdgeS002G003082F04AtanP4 q11EdgeS002G003082F04AtanP5 q11EdgeS002G003082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_306baae4ca6f0be9 : q11EdgeS002G003082F04AtanP6 = N3.frac (25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanP6_exact : (q11EdgeS002G003082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G003082F04AtanP6 = N3.frac (25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_306baae4ca6f0be9
  have hBridge2 : q11EdgeS002G003082F04AtanP5 = N3.frac (47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da3b55725cfd6758
  have hBridge3 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23320120683 : Int) * (23320120683 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (543828028669684386489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082F04AtanDown ^ 2) = (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanDown) := pow_two q11EdgeS002G003082F04AtanDown
  have hBridge10 : (q11EdgeS002G003082F04AtanDown ^ 2) = N3.frac (543828028669684386489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47567238126681702884694221378194609873792457741323817301991105567483784865643561314225384870806516071449 : Int) * (543828028669684386489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082F04AtanP5 * (q11EdgeS002G003082F04AtanDown ^ 2)) = N3.frac (25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082F04AtanP5 * (q11EdgeS002G003082F04AtanDown ^ 2)) = q11EdgeS002G003082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082F04AtanDown ^ 2) 5 q11EdgeS002G003082F04AtanP5 q11EdgeS002G003082F04AtanP6 q11EdgeS002G003082F04AtanP5_exact hBridge19
def q11EdgeS002G003082F04AtanSeries : QI := ⟨((364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Rat) / (5005 * 2 ^ 520)), ((364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G003082F04AtanShifted : QI := ⟨((364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Rat) / (5005 * 2 ^ 520)), ((364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G003082F04AtanPositive : QI := ⟨((507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G003082F04AtanValue : QI := ⟨((425948050339 : Rat) / 274877906944), ((851896100679 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0f0208ba9b26eb9f : q11EdgeS002G003082F04AtanSeries.lo = N3.frac (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cebfd2655c2651c5 : q11EdgeS002G003082F04AtanSeries.hi = N3.frac (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanSeries_exact : atser q11EdgeS002G003082F04AtanRatio = q11EdgeS002G003082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082F04AtanRatio q11EdgeS002G003082F04AtanDown q11EdgeS002G003082F04AtanUp q11EdgeS002G003082F04AtanH0 q11EdgeS002G003082F04AtanP6 q11EdgeS002G003082F04AtanSeries
    q11EdgeS002G003082F04AtanDown_exact q11EdgeS002G003082F04AtanUp_exact q11EdgeS002G003082F04AtanH0_exact q11EdgeS002G003082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F04AtanDown = N3.frac (23320120683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082F04AtanUp = N3.frac (5830030171) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G003082F04AtanH0 = N3.frac (994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16ee4a5079bc2b86
  have hBridge7 : q11EdgeS002G003082F04AtanP6 = N3.frac (25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_306baae4ca6f0be9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23320120683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23320120683 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (23320120683 : Int) * (994017170051916610072881490862782933750741867618130392065439632838424961061065061848243158135124336521153826660294077155477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (23180600366584828722351849792477059808300094193635610501796157871243279931583612974815889479240152748883611620125320723535836994430791 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanH0) = N3.frac (23180600366584828722351849792477059808300094193635610501796157871243279931583612974815889479240152748883611620125320723535836994430791) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23320120683 : Int) * (25868397339694761345308175652817248039913686530514869454988002666871964415554393555616451054701823820162381014503842054252561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (603254147837477980955470092050260533234732370795038317816310658508580056280010020067853111055809166066390813914857570072340355881819163 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanP6) = N3.frac (603254147837477980955470092050260533234732370795038317816310658508580056280010020067853111055809166066390813914857570072340355881819163) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (603254147837477980955470092050260533234732370795038317816310658508580056280010020067853111055809166066390813914857570072340355881819163 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (603254147837477980955470092050260533234732370795038317816310658508580056280010020067853111055809166066390813914857570072340355881819163 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanP6) / (13 : Rat)) = N3.frac (603254147837477980955470092050260533234732370795038317816310658508580056280010020067853111055809166066390813914857570072340355881819163) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23180600366584828722351849792477059808300094193635610501796157871243279931583612974815889479240152748883611620125320723535836994430791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (603254147837477980955470092050260533234732370795038317816310658508580056280010020067853111055809166066390813914857570072340355881819163 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanH0) - ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanP6) / (13 : Rat))) = N3.frac (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23180600366584828722351849792477059808300094193635610501796157871243279931583612974815889479240152748883611620125320723535836994430791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (603254147837477980955470092050260533234732370795038317816310658508580056280010020067853111055809166066390813914857570072340355881819163 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (364307141865325588392703673461188463580714348124767076012184869135718859202726430294464426686384222507361263531186200244863399189004792396025305709399799825563 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanH0) + ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanP6) / (13 : Rat))) = N3.frac (364307141865325588392703673461188463580714348124767076012184869135718859202726430294464426686384222507361263531186200244863399189004792396025305709399799825563) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5830030171 : Int) * 1099511627776 - (23320120683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G003082F04AtanUp - q11EdgeS002G003082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((364307141865325588392703673461188463580714348124767076012184869135718859202726430294464426686384222507361263531186200244863399189004792396025305709399799825563 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanH0) + ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F04AtanUp - q11EdgeS002G003082F04AtanDown)) = N3.frac (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082F04AtanSeries.lo = N3.frac (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f0208ba9b26eb9f
  have hBridge52 : q11EdgeS002G003082F04AtanSeries.hi = N3.frac (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cebfd2655c2651c5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanH0) - ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanP6) / (13 : Rat))) = q11EdgeS002G003082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanH0) + ((q11EdgeS002G003082F04AtanDown * q11EdgeS002G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G003082F04AtanUp - q11EdgeS002G003082F04AtanDown)) = q11EdgeS002G003082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_994643082c1ded80 : q11EdgeS002G003082F04AtanShifted.lo = N3.frac (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df016165b1d18dcf : q11EdgeS002G003082F04AtanShifted.hi = N3.frac (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanShifted_exact : atanS q11EdgeS002G003082F04AtanReduced = q11EdgeS002G003082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082F04AtanReduced q11EdgeS002G003082F04AtanRatio q11EdgeS002G003082F04AtanIndex q11EdgeS002G003082F04AtanSeries q11EdgeS002G003082F04AtanShifted
    q11EdgeS002G003082F04AtanIndex_exact q11EdgeS002G003082F04AtanRatio_exact q11EdgeS002G003082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F04AtanSeries.lo = N3.frac (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f0208ba9b26eb9f
  have hBridge5 : q11EdgeS002G003082F04AtanSeries.hi = N3.frac (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cebfd2655c2651c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082F04AtanSeries.lo) = N3.frac (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082F04AtanSeries.hi) = N3.frac (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082F04AtanShifted.lo = N3.frac (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_994643082c1ded80
  have hBridge17 : q11EdgeS002G003082F04AtanShifted.hi = N3.frac (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df016165b1d18dcf
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082F04AtanSeries.lo) = q11EdgeS002G003082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082F04AtanSeries.hi) = q11EdgeS002G003082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_73c27a518217b537 : q11EdgeS002G003082F04AtanPositive.lo = N3.frac (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a64382b1cca2ae3d : q11EdgeS002G003082F04AtanPositive.hi = N3.frac (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082F04AtanPositive_exact : atanP q11EdgeS002G003082F04AtanMagnitude = q11EdgeS002G003082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082F04AtanMagnitude q11EdgeS002G003082F04AtanReduced q11EdgeS002G003082F04AtanShifted q11EdgeS002G003082F04AtanPositive
    q11EdgeS002G003082F04AtanReduced_exact q11EdgeS002G003082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F04AtanMagnitude = N3.frac (8655362521469334850349) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (1 : Int) * 183576138225000000000 < (8655362521469334850349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8471786383244334850348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082F04AtanShifted.lo = N3.frac (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_994643082c1ded80
  have hBridge24 : q11EdgeS002G003082F04AtanShifted.hi = N3.frac (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df016165b1d18dcf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (364307141880949939887035214579253357715829145485038809716223049745768939785651415847257353615086354553194040846841134035126039336596509514300143577357782156443 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F04AtanShifted.hi) = N3.frac (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (364307141865325588392239167767353605535378636153888375401594125210206679698007871087412820043048614791909016635673227186992278262290352067069603635370799070053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F04AtanShifted.lo) = N3.frac (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082F04AtanPositive.lo = N3.frac (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73c27a518217b537
  have hBridge46 : q11EdgeS002G003082F04AtanPositive.hi = N3.frac (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a64382b1cca2ae3d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082F04AtanShifted.hi) = q11EdgeS002G003082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082F04AtanShifted.lo) = q11EdgeS002G003082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082F04AtanValue_exact : atanI q11EdgeS002G003082F04AtanArgument = q11EdgeS002G003082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082F04AtanArgument q11EdgeS002G003082F04AtanMagnitude q11EdgeS002G003082F04AtanPositive q11EdgeS002G003082F04AtanValue
    q11EdgeS002G003082F04AtanMagnitude_exact q11EdgeS002G003082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F04AtanArgument = N3.frac (8655362521469334850349) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (0 : Int) * 183576138225000000000 ≤ (8655362521469334850349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8655362521469334850349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082F04AtanPositive.lo = N3.frac (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73c27a518217b537
  have hBridge10 : q11EdgeS002G003082F04AtanPositive.hi = N3.frac (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a64382b1cca2ae3d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1703792201356 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 256294004244725931010143245641198373319778545483111640739007177657672241426653870986491420631860316867577958627191901364426849259986022095655027161563559928901416527748661248 rfl
  have hInt13 : (507748570009217560724576396069235484450212917568735523088648870175719243351815360298648197851430667461281225474365399375336690996529625428745039104602096128027177242555718673 : Int) * 1099511627776 < ((1703792201356 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71372395605677870178177043011244301817107323325799144688270288288750751593454051957323915609962689263225798453976861743595798120257105748983158450132977671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G003082F04AtanPositive.lo) = N3.frac (1703792201356) 1099511627776 := root129_rdn_cert (1703792201356 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1703792201358 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 256294006055832404793610679513456782108767769203554364955851780278010131482300548040200727824365312397764082572625603919099035314819696983815614681235644607319828135344603135 rfl
  have hInt17 : (507748570009515571580836539874439570872926417459628627011411030166575516412093142143605619014117986475133698766047535090197362634457483050575407696231762219795343451375920111 : Int) * 1099511627776 ≤ (1703792201358 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71372393794571396394709609138985893028118099605356420471425685668412861537807374903614608417457693733039674508543159188923612065423430860822570930460892992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G003082F04AtanPositive.hi) = N3.frac (1703792201358) 1099511627776 := root129_rup_cert (1703792201358 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082F04AtanValue.lo = N3.frac (425948050339) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G003082F04AtanValue.hi = N3.frac (851896100679) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703792201356 : Int) * 274877906944 = (425948050339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082F04AtanPositive.lo) = q11EdgeS002G003082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703792201358 : Int) * 549755813888 = (851896100679 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082F04AtanPositive.hi) = q11EdgeS002G003082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082F04 : EV := ⟨⟨((1827340745451 : Rat) / 274877906944), ((7309362982051 : Rat) / 1099511627776)⟩, ⟨((2123328467709 : Rat) / 1099511627776), ((4246656935489 : Rat) / 2199023255552)⟩, ⟨((425948050339 : Rat) / 274877906944), ((851896100679 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G003082F04AtU_exact : edge q11EdgeS002G003082F04U q11EdgeS002G003082Y = q11EdgeS002G003082F04 := by
  refine q11Edge082_exact q11EdgeS002G003082F04U q11EdgeS002G003082Y q11EdgeS002G003082F04LogArgument q11EdgeS002G003082F04AtanArgument q11EdgeS002G003082F04LogValue q11EdgeS002G003082F04AtanValue q11EdgeS002G003082F04
    q11EdgeS002G003082F04LogArgument_exact q11EdgeS002G003082F04AtanArgument_exact q11EdgeS002G003082F04LogValue_exact q11EdgeS002G003082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082F04U = N3.frac (8655362521469334850349) (1255141045903107005000) := rfl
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
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (8655362521469334850349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8655362521469334850349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082F04LogValue.lo = N3.frac (2123328467709) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G003082F04LogValue.hi = N3.frac (4246656935489) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2123328467709 : Int) * (1099511627776 : Int) = (2123328467709 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.lo) = N3.frac (2123328467709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4246656935489 : Int) * (2199023255552 : Int) = (4246656935489 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.hi) = N3.frac (4246656935489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082F04AtanValue.lo = N3.frac (425948050339) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G003082F04AtanValue.hi = N3.frac (851896100679) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2123328467709 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023816839933 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.lo) - (1 : Rat)) = N3.frac (1023816839933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8655362521469334850349 : Int) * (1023816839933 : Int) * (1380042174469396319043458170880000 : Int) = (8861505905205257274447740642186617 : Int) * 1255141045903107005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.lo) - (1 : Rat))) = N3.frac (8861505905205257274447740642186617) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (425948050339 : Int) * (1078157948804215874252701696 : Int) = (244355931767817256588359375 : Int) * 251028209180621401 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082F04AtanValue.lo) = N3.frac (244355931767817256588359375) (1078157948804215874252701696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8861505905205257274447740642186617 : Int) * 1078157948804215874252701696 + (244355931767817256588359375 : Int) * 1380042174469396319043458170880000) * (1380042174469396319043458170880000 : Int) = (9174281497868063362880840642186617 : Int) * 1380042174469396319043458170880000 * 1078157948804215874252701696 := rfl
  have hBridge57 : ((q11EdgeS002G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F04AtanValue.lo)) = N3.frac (9174281497868063362880840642186617) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4246656935489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047633679937 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.hi) - (1 : Rat)) = N3.frac (2047633679937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8655362521469334850349 : Int) * (2047633679937 : Int) * (2760084348938792638086916341760000 : Int) = (17723011811025045287919804058748013 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.hi) - (1 : Rat))) = N3.frac (17723011811025045287919804058748013) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (851896100679 : Int) * (2156315897608431748505403392 : Int) = (488711863536208188608671875 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082F04AtanValue.hi) = N3.frac (488711863536208188608671875) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17723011811025045287919804058748013 : Int) * 2156315897608431748505403392 + (488711863536208188608671875 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (18348562996351391769338904058748013 : Int) * 2760084348938792638086916341760000 * 2156315897608431748505403392 := rfl
  have hBridge77 : ((q11EdgeS002G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F04AtanValue.hi)) = N3.frac (18348562996351391769338904058748013) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380042174469396319043458170880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7309362981804 : Int) * 1380042174469396319043458170880000 ≤ (9174281497868063362880840642186617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1251141698508546250679870965153792 rfl
  have hInt80 : (9174281497868063362880840642186617 : Int) * 1099511627776 < ((7309362981804 : Int)+1) * 1380042174469396319043458170880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128900475960850068363587205726207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F04AtanValue.lo))) = N3.frac (7309362981804) 1099511627776 := root129_rdn_cert (7309362981804 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7309362982051 : Int)-1) * 2760084348938792638086916341760000 < (18348562996351391769338904058748013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12603135337890142170360827609087 rfl
  have hInt84 : (18348562996351391769338904058748013 : Int) * 1099511627776 ≤ (7309362982051 : Int) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2747481213600902495916555514150912 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F04AtanValue.hi))) = N3.frac (7309362982051) 1099511627776 := root129_rup_cert (7309362982051 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082F04.g.lo = N3.frac (1827340745451) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7309362981804 : Int) * 274877906944 = (1827340745451 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F04AtanValue.lo))) = q11EdgeS002G003082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082F04.g.hi = N3.frac (7309362982051) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7309362982051 : Int) * 1099511627776 = (7309362982051 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082F04AtanValue.hi))) = q11EdgeS002G003082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082F04.l.lo = N3.frac (2123328467709) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2123328467709 : Int) * 1099511627776 = (2123328467709 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.lo) = q11EdgeS002G003082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082F04.l.hi = N3.frac (4246656935489) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4246656935489 : Int) * 2199023255552 = (4246656935489 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082F04LogValue.hi) = q11EdgeS002G003082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082F04.a.lo = N3.frac (425948050339) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425948050339 : Int) * 274877906944 = (425948050339 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G003082F04AtanValue.lo = q11EdgeS002G003082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082F04.a.hi = N3.frac (851896100679) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851896100679 : Int) * 549755813888 = (851896100679 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G003082F04AtanValue.hi = q11EdgeS002G003082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082F04_exact : edge (q11EdgeS002G003082X + frequencyEdge 4) q11EdgeS002G003082Y = q11EdgeS002G003082F04 := by
  rw [q11EdgeS002G003082F04U_exact]
  exact q11EdgeS002G003082F04AtU_exact

end Li2Lean.P0.Q11Data
end
