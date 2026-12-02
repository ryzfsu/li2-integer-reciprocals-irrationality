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
def q11EdgeS002G003082P08U : Rat := ((1438301507526469571599 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082P08LogArgument : Rat := ((2102411425078519311868767409205634587416801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082P08AtanArgument : Rat := ((1438301507526469571599 : Rat) / 183576138225000000000)
theorem q11EdgeS002G003082P08U_exact : q11EdgeS002G003082X - pinnedEdge 8 = q11EdgeS002G003082P08U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (40 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (1438301507526469571599 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 8) = N3.frac (1438301507526469571599) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P08U = N3.frac (1438301507526469571599) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1438301507526469571599 : Int) * 1255141045903107005000 = (1438301507526469571599 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 8) = q11EdgeS002G003082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P08LogArgument_exact : q11EdgeS002G003082P08U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P08LogArgument := by
  have hBridge1 : q11EdgeS002G003082P08U = N3.frac (1438301507526469571599) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1438301507526469571599 : Int) * (1438301507526469571599 : Int) * (1575379045110745365820642712480070025000000 : Int) = (2068711226552915005718142409205634587416801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082P08U * q11EdgeS002G003082P08U) = N3.frac (2068711226552915005718142409205634587416801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08U ^ 2) = (q11EdgeS002G003082P08U * q11EdgeS002G003082P08U) := pow_two q11EdgeS002G003082P08U
  have hBridge8 : (q11EdgeS002G003082P08U ^ 2) = N3.frac (2068711226552915005718142409205634587416801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2068711226552915005718142409205634587416801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (2102411425078519311868767409205634587416801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P08U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (2102411425078519311868767409205634587416801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P08LogArgument = N3.frac (2102411425078519311868767409205634587416801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2102411425078519311868767409205634587416801 : Int) * 1575379045110745365820642712480070025000000 = (2102411425078519311868767409205634587416801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082P08U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P08AtanArgument_exact : q11EdgeS002G003082P08U / q11EdgeS002G003082Y = q11EdgeS002G003082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P08U = N3.frac (1438301507526469571599) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1438301507526469571599 : Int) * 251028209180621401 * (183576138225000000000 : Int) = (1438301507526469571599 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P08U / q11EdgeS002G003082Y) = N3.frac (1438301507526469571599) (183576138225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P08AtanArgument = N3.frac (1438301507526469571599) (183576138225000000000) := rfl
  have hInt10 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1438301507526469571599 : Int) * 183576138225000000000 = (1438301507526469571599 : Int) * 183576138225000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P08U / q11EdgeS002G003082Y) = q11EdgeS002G003082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P08LogK : Int := 1
def q11EdgeS002G003082P08LogDown : Rat := ((733672894601 : Rat) / 1099511627776)
def q11EdgeS002G003082P08LogUp : Rat := ((366836447301 : Rat) / 549755813888)
def q11EdgeS002G003082P08LogY : Rat := ((-365838733175 : Rat) / 1833184522377)
theorem q11EdgeS002G003082P08LogK_exact : logRed q11EdgeS002G003082P08LogArgument = q11EdgeS002G003082P08LogK := by
  have hBridge1 : q11EdgeS002G003082P08LogArgument = N3.frac (2102411425078519311868767409205634587416801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-544732961788905962057544478552545397176799 : Int) * 2102411425078519311868767409205634587416801 + (726969681383154278840242533490618309219028 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P08LogArgument.num = (2102411425078519311868767409205634587416801 : Int) ∧ q11EdgeS002G003082P08LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (-544732961788905962057544478552545397176799) (726969681383154278840242533490618309219028) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2102411425078519311868767409205634587416801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2102411425078519311868767409205634587416801 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2102411425078519311868767409205634587416801 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2102411425078519311868767409205634587416801 : Int) * 1 * (1575379045110745365820642712480070025000000 : Int) = (2102411425078519311868767409205634587416801 : Int) * 1575379045110745365820642712480070025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P08LogArgument / pow2z (0 : Int)) = N3.frac (2102411425078519311868767409205634587416801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt41 : (4 : Int) * 1575379045110745365820642712480070025000000 < (2102411425078519311868767409205634587416801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5718094792576472323731377696623662250402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G003082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2102411425078519311868767409205634587416801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G003082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G003082P08LogDown_exact : rdn (q11EdgeS002G003082P08LogArgument / pow2z q11EdgeS002G003082P08LogK) = q11EdgeS002G003082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogArgument = N3.frac (2102411425078519311868767409205634587416801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3150758090221490731641285424960140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2102411425078519311868767409205634587416801 : Int) * 1 * (3150758090221490731641285424960140050000000 : Int) = (2102411425078519311868767409205634587416801 : Int) * 1575379045110745365820642712480070025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P08LogArgument / pow2z q11EdgeS002G003082P08LogK) = N3.frac (2102411425078519311868767409205634587416801) (3150758090221490731641285424960140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3150758090221490731641285424960140050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733672894601 : Int) * 3150758090221490731641285424960140050000000 ≤ (2102411425078519311868767409205634587416801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2622818904124673263487246791844164430664576 rfl
  have hInt18 : (2102411425078519311868767409205634587416801 : Int) * 1099511627776 < ((733672894601 : Int)+1) * 3150758090221490731641285424960140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527939186096817468154038633115975619335423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P08LogArgument / pow2z q11EdgeS002G003082P08LogK)) = N3.frac (733672894601) 1099511627776 := root129_rdn_cert (733672894601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P08LogDown = N3.frac (733672894601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733672894601 : Int) * 1099511627776 = (733672894601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P08LogArgument / pow2z q11EdgeS002G003082P08LogK)) = q11EdgeS002G003082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P08LogUp_exact : rup (q11EdgeS002G003082P08LogArgument / pow2z q11EdgeS002G003082P08LogK) = q11EdgeS002G003082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogArgument = N3.frac (2102411425078519311868767409205634587416801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3150758090221490731641285424960140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2102411425078519311868767409205634587416801 : Int) * 1 * (3150758090221490731641285424960140050000000 : Int) = (2102411425078519311868767409205634587416801 : Int) * 1575379045110745365820642712480070025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P08LogArgument / pow2z q11EdgeS002G003082P08LogK) = N3.frac (2102411425078519311868767409205634587416801) (3150758090221490731641285424960140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3150758090221490731641285424960140050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733672894602 : Int)-1) * 3150758090221490731641285424960140050000000 < (2102411425078519311868767409205634587416801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622818904124673263487246791844164430664575 rfl
  have hInt18 : (2102411425078519311868767409205634587416801 : Int) * 1099511627776 ≤ (733672894602 : Int) * 3150758090221490731641285424960140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 527939186096817468154038633115975619335424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P08LogArgument / pow2z q11EdgeS002G003082P08LogK)) = N3.frac (733672894602) 1099511627776 := root129_rup_cert (733672894602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P08LogUp = N3.frac (366836447301) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733672894602 : Int) * 549755813888 = (366836447301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P08LogArgument / pow2z q11EdgeS002G003082P08LogK)) = q11EdgeS002G003082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P08LogY_exact : logCoordinate q11EdgeS002G003082P08LogDown = q11EdgeS002G003082P08LogY := by
  have hBridge1 : q11EdgeS002G003082P08LogDown = N3.frac (733672894601) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733672894601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365838733175 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P08LogDown - (1 : Rat)) = N3.frac (-365838733175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733672894601 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833184522377 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P08LogDown + (1 : Rat)) = N3.frac (1833184522377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365838733175 : Int) * 1099511627776 * (1833184522377 : Int) = (-365838733175 : Int) * 1099511627776 * (1833184522377 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P08LogDown - (1 : Rat)) / (q11EdgeS002G003082P08LogDown + (1 : Rat))) = N3.frac (-365838733175) (1833184522377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P08LogDown = ((q11EdgeS002G003082P08LogDown - (1 : Rat)) / (q11EdgeS002G003082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P08LogDown = N3.frac (-365838733175) (1833184522377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt23 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365838733175 : Int) * 1833184522377 = (-365838733175 : Int) * 1833184522377 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P08LogDown = q11EdgeS002G003082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P08LogH0 : Rat := ((33451835317296209265118791981141619450260268247759096600942536940223070285871487689323539127086941686718656988088133988896348 : Rat) / 33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973)
def q11EdgeS002G003082P08LogH1 : Rat := ((3354069495412618151883369128268116657863674741272077293389811871634893570638712078090221968507371279 : Rat) / 9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837)
def q11EdgeS002G003082P08LogH2 : Rat := ((3008111012241171308030144663690279522552424577956698760252611600312253496928 : Rat) / 14611601541345772249120923085935944540252391140171127484170951139739800625265)
def q11EdgeS002G003082P08LogH3 : Rat := ((128200836281352096435898660771341299685374372390551 : Rat) / 869591833363902006894702482313943015272759661461357)
def q11EdgeS002G003082P08LogH4 : Rat := ((4241195803569809484584116 : Rat) / 36966220423908485751031419)
def q11EdgeS002G003082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P08LogP1 : Rat := ((133837978691088845580625 : Rat) / 3360565493082589613730129)
def q11EdgeS002G003082P08LogP2 : Rat := ((17912604540116351899333964438460946593375390625 : Rat) / 11293400433297428660970162107973285912633242356641)
def q11EdgeS002G003082P08LogP3 : Rat := ((2397386784741993615914589157996841098621182737114026724233664306640625 : Rat) / 37952211795703304543171228794638816987668548416028902556288184778544936689)
def q11EdgeS002G003082P08LogP4 : Rat := ((320861401410596942720507926517626826116725443860407025422392819218161565208416699371337890625 : Rat) / 127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881)
def q11EdgeS002G003082P08LogP5 : Rat := ((42943441404784378078925563117366586383526635623750088633152394116374204470459549407115674282422231259250640869140625 : Rat) / 428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649)
def q11EdgeS002G003082P08LogP6 : Rat := ((5747463395655554033762570766400636384165166131430604498870356325567432189178820212542959747710574369728421552639772836322844028472900390625 : Rat) / 1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721)
theorem q11EdgeS002G003082P08LogH6_exact : hsum (q11EdgeS002G003082P08LogY ^ 2) 6 0 = q11EdgeS002G003082P08LogH6 := by
  have hBridge1 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt2 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge6 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge8 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P08LogH5_exact : hsum (q11EdgeS002G003082P08LogY ^ 2) 5 1 = q11EdgeS002G003082P08LogH5 := by
  have hBridge1 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt2 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge6 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge8 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133837978691088845580625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3360565493082589613730129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH6)) = q11EdgeS002G003082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 5 0 q11EdgeS002G003082P08LogH6 q11EdgeS002G003082P08LogH5 q11EdgeS002G003082P08LogH6_exact hBridge32
theorem q11EdgeS002G003082P08LogH4_exact : hsum (q11EdgeS002G003082P08LogY ^ 2) 4 2 = q11EdgeS002G003082P08LogH4 := by
  have hBridge1 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt2 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge6 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge8 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogH4 = N3.frac (4241195803569809484584116) (36966220423908485751031419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36966220423908485751031419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133837978691088845580625 : Int) * (1 : Int) * (36966220423908485751031419 : Int) = (133837978691088845580625 : Int) * 3360565493082589613730129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH5) = N3.frac (133837978691088845580625) (36966220423908485751031419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36966220423908485751031419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36966220423908485751031419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36966220423908485751031419 + (133837978691088845580625 : Int) * 9) * (36966220423908485751031419 : Int) = (4241195803569809484584116 : Int) * 9 * 36966220423908485751031419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH5)) = N3.frac (4241195803569809484584116) (36966220423908485751031419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36966220423908485751031419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36966220423908485751031419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4241195803569809484584116 : Int) * 36966220423908485751031419 = (4241195803569809484584116 : Int) * 36966220423908485751031419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH5)) = q11EdgeS002G003082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 4 1 q11EdgeS002G003082P08LogH5 q11EdgeS002G003082P08LogH4 q11EdgeS002G003082P08LogH5_exact hBridge32
theorem q11EdgeS002G003082P08LogH3_exact : hsum (q11EdgeS002G003082P08LogY ^ 2) 3 3 = q11EdgeS002G003082P08LogH3 := by
  have hBridge1 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt2 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge6 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge8 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogH3 = N3.frac (128200836281352096435898660771341299685374372390551) (869591833363902006894702482313943015272759661461357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P08LogH4 = N3.frac (4241195803569809484584116) (36966220423908485751031419) := rfl
  have hInt19 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36966220423908485751031419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124227404766271715270671783187706145038965665923051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133837978691088845580625 : Int) * (4241195803569809484584116 : Int) * (124227404766271715270671783187706145038965665923051 : Int) = (567633073582911595032411083376450663772672352500 : Int) * 3360565493082589613730129 * 36966220423908485751031419 := rfl
  have hBridge23 : ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH4) = N3.frac (567633073582911595032411083376450663772672352500) (124227404766271715270671783187706145038965665923051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124227404766271715270671783187706145038965665923051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (869591833363902006894702482313943015272759661461357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124227404766271715270671783187706145038965665923051 + (567633073582911595032411083376450663772672352500 : Int) * 7) * (869591833363902006894702482313943015272759661461357 : Int) = (128200836281352096435898660771341299685374372390551 : Int) * 7 * 124227404766271715270671783187706145038965665923051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH4)) = N3.frac (128200836281352096435898660771341299685374372390551) (869591833363902006894702482313943015272759661461357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (869591833363902006894702482313943015272759661461357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (869591833363902006894702482313943015272759661461357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128200836281352096435898660771341299685374372390551 : Int) * 869591833363902006894702482313943015272759661461357 = (128200836281352096435898660771341299685374372390551 : Int) * 869591833363902006894702482313943015272759661461357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH4)) = q11EdgeS002G003082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 3 2 q11EdgeS002G003082P08LogH4 q11EdgeS002G003082P08LogH3 q11EdgeS002G003082P08LogH4_exact hBridge32
theorem q11EdgeS002G003082P08LogH2_exact : hsum (q11EdgeS002G003082P08LogY ^ 2) 2 4 = q11EdgeS002G003082P08LogH2 := by
  have hBridge1 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt2 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge6 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge8 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogH2 = N3.frac (3008111012241171308030144663690279522552424577956698760252611600312253496928) (14611601541345772249120923085935944540252391140171127484170951139739800625265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P08LogH3 = N3.frac (128200836281352096435898660771341299685374372390551) (869591833363902006894702482313943015272759661461357) := rfl
  have hInt19 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (869591833363902006894702482313943015272759661461357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2922320308269154449824184617187188908050478228034225496834190227947960125053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133837978691088845580625 : Int) * (128200836281352096435898660771341299685374372390551 : Int) * (2922320308269154449824184617187188908050478228034225496834190227947960125053 : Int) = (17158140794403371641192009300618122900389269984494652683684274472858674375 : Int) * 3360565493082589613730129 * 869591833363902006894702482313943015272759661461357 := rfl
  have hBridge23 : ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH3) = N3.frac (17158140794403371641192009300618122900389269984494652683684274472858674375) (2922320308269154449824184617187188908050478228034225496834190227947960125053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2922320308269154449824184617187188908050478228034225496834190227947960125053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14611601541345772249120923085935944540252391140171127484170951139739800625265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2922320308269154449824184617187188908050478228034225496834190227947960125053 + (17158140794403371641192009300618122900389269984494652683684274472858674375 : Int) * 5) * (14611601541345772249120923085935944540252391140171127484170951139739800625265 : Int) = (3008111012241171308030144663690279522552424577956698760252611600312253496928 : Int) * 5 * 2922320308269154449824184617187188908050478228034225496834190227947960125053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH3)) = N3.frac (3008111012241171308030144663690279522552424577956698760252611600312253496928) (14611601541345772249120923085935944540252391140171127484170951139739800625265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14611601541345772249120923085935944540252391140171127484170951139739800625265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14611601541345772249120923085935944540252391140171127484170951139739800625265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3008111012241171308030144663690279522552424577956698760252611600312253496928 : Int) * 14611601541345772249120923085935944540252391140171127484170951139739800625265 = (3008111012241171308030144663690279522552424577956698760252611600312253496928 : Int) * 14611601541345772249120923085935944540252391140171127484170951139739800625265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH3)) = q11EdgeS002G003082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 2 3 q11EdgeS002G003082P08LogH3 q11EdgeS002G003082P08LogH2 q11EdgeS002G003082P08LogH3_exact hBridge32
theorem q11EdgeS002G003082P08LogH1_exact : hsum (q11EdgeS002G003082P08LogY ^ 2) 1 5 = q11EdgeS002G003082P08LogH1 := by
  have hBridge1 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt2 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge6 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge8 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogH1 = N3.frac (3354069495412618151883369128268116657863674741272077293389811871634893570638712078090221968507371279) (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P08LogH2 = N3.frac (3008111012241171308030144663690279522552424577956698760252611600312253496928) (14611601541345772249120923085935944540252391140171127484170951139739800625265) := rfl
  have hInt19 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14611601541345772249120923085935944540252391140171127484170951139739800625265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133837978691088845580625 : Int) * (3008111012241171308030144663690279522552424577956698760252611600312253496928 : Int) * (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 : Int) = (80519899511352716609297224406403804218170672566860606987805046523430730683468450110896950962764000 : Int) * 3360565493082589613730129 * 14611601541345772249120923085935944540252391140171127484170951139739800625265 := rfl
  have hBridge23 : ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH2) = N3.frac (80519899511352716609297224406403804218170672566860606987805046523430730683468450110896950962764000) (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 + (80519899511352716609297224406403804218170672566860606987805046523430730683468450110896950962764000 : Int) * 3) * (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 : Int) = (3354069495412618151883369128268116657863674741272077293389811871634893570638712078090221968507371279 : Int) * 3 * 9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH2)) = N3.frac (3354069495412618151883369128268116657863674741272077293389811871634893570638712078090221968507371279) (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3354069495412618151883369128268116657863674741272077293389811871634893570638712078090221968507371279 : Int) * 9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 = (3354069495412618151883369128268116657863674741272077293389811871634893570638712078090221968507371279 : Int) * 9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH2)) = q11EdgeS002G003082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 1 4 q11EdgeS002G003082P08LogH2 q11EdgeS002G003082P08LogH1 q11EdgeS002G003082P08LogH2_exact hBridge32
theorem q11EdgeS002G003082P08LogH0_exact : hsum (q11EdgeS002G003082P08LogY ^ 2) 0 6 = q11EdgeS002G003082P08LogH0 := by
  have hBridge1 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt2 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge6 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge8 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P08LogH0 = N3.frac (33451835317296209265118791981141619450260268247759096600942536940223070285871487689323539127086941686718656988088133988896348) (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P08LogH1 = N3.frac (3354069495412618151883369128268116657863674741272077293389811871634893570638712078090221968507371279) (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837) := rfl
  have hInt19 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133837978691088845580625 : Int) * (3354069495412618151883369128268116657863674741272077293389811871634893570638712078090221968507371279 : Int) * (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 : Int) = (448901881655465104716062693740090935357342818530470351680495060790600809349391770454416931623229756427154583654875203869375 : Int) * 3360565493082589613730129 * 9820648787703796305822215711585138560936512206115650059206020475334388519865730883937975052633821837 := rfl
  have hBridge23 : ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH1) = N3.frac (448901881655465104716062693740090935357342818530470351680495060790600809349391770454416931623229756427154583654875203869375) (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 + (448901881655465104716062693740090935357342818530470351680495060790600809349391770454416931623229756427154583654875203869375 : Int) * 1) * (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 : Int) = (33451835317296209265118791981141619450260268247759096600942536940223070285871487689323539127086941686718656988088133988896348 : Int) * 1 * 33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH1)) = N3.frac (33451835317296209265118791981141619450260268247759096600942536940223070285871487689323539127086941686718656988088133988896348) (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33451835317296209265118791981141619450260268247759096600942536940223070285871487689323539127086941686718656988088133988896348 : Int) * 33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 = (33451835317296209265118791981141619450260268247759096600942536940223070285871487689323539127086941686718656988088133988896348 : Int) * 33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P08LogY ^ 2) * q11EdgeS002G003082P08LogH1)) = q11EdgeS002G003082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 0 5 q11EdgeS002G003082P08LogH1 q11EdgeS002G003082P08LogH0 q11EdgeS002G003082P08LogH1_exact hBridge32
theorem q11EdgeS002G003082P08LogP0_exact : (q11EdgeS002G003082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P08LogP0 := by
  have hBridge1 : q11EdgeS002G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P08LogP1_exact : (q11EdgeS002G003082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P08LogP1 := by
  have hBridge1 : q11EdgeS002G003082P08LogP1 = N3.frac (133837978691088845580625) (3360565493082589613730129) := rfl
  have hBridge2 : q11EdgeS002G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt4 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge8 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge10 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133837978691088845580625 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1 * 3360565493082589613730129 := rfl
  have hBridge15 : (q11EdgeS002G003082P08LogP0 * (q11EdgeS002G003082P08LogY ^ 2)) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133837978691088845580625 : Int) * 3360565493082589613730129 = (133837978691088845580625 : Int) * 3360565493082589613730129 := rfl
  have hBridge19 : (q11EdgeS002G003082P08LogP0 * (q11EdgeS002G003082P08LogY ^ 2)) = q11EdgeS002G003082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 0 q11EdgeS002G003082P08LogP0 q11EdgeS002G003082P08LogP1 q11EdgeS002G003082P08LogP0_exact hBridge19
theorem q11EdgeS002G003082P08LogP2_exact : (q11EdgeS002G003082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P08LogP2 := by
  have hBridge1 : q11EdgeS002G003082P08LogP2 = N3.frac (17912604540116351899333964438460946593375390625) (11293400433297428660970162107973285912633242356641) := rfl
  have hBridge2 : q11EdgeS002G003082P08LogP1 = N3.frac (133837978691088845580625) (3360565493082589613730129) := rfl
  have hBridge3 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt4 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge8 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge10 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge9.trans hBridge8
  have hInt11 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11293400433297428660970162107973285912633242356641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133837978691088845580625 : Int) * (133837978691088845580625 : Int) * (11293400433297428660970162107973285912633242356641 : Int) = (17912604540116351899333964438460946593375390625 : Int) * 3360565493082589613730129 * 3360565493082589613730129 := rfl
  have hBridge15 : (q11EdgeS002G003082P08LogP1 * (q11EdgeS002G003082P08LogY ^ 2)) = N3.frac (17912604540116351899333964438460946593375390625) (11293400433297428660970162107973285912633242356641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11293400433297428660970162107973285912633242356641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11293400433297428660970162107973285912633242356641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17912604540116351899333964438460946593375390625 : Int) * 11293400433297428660970162107973285912633242356641 = (17912604540116351899333964438460946593375390625 : Int) * 11293400433297428660970162107973285912633242356641 := rfl
  have hBridge19 : (q11EdgeS002G003082P08LogP1 * (q11EdgeS002G003082P08LogY ^ 2)) = q11EdgeS002G003082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 1 q11EdgeS002G003082P08LogP1 q11EdgeS002G003082P08LogP2 q11EdgeS002G003082P08LogP1_exact hBridge19
theorem q11EdgeS002G003082P08LogP3_exact : (q11EdgeS002G003082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P08LogP3 := by
  have hBridge1 : q11EdgeS002G003082P08LogP3 = N3.frac (2397386784741993615914589157996841098621182737114026724233664306640625) (37952211795703304543171228794638816987668548416028902556288184778544936689) := rfl
  have hBridge2 : q11EdgeS002G003082P08LogP2 = N3.frac (17912604540116351899333964438460946593375390625) (11293400433297428660970162107973285912633242356641) := rfl
  have hBridge3 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt4 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge8 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge10 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge9.trans hBridge8
  have hInt11 : (11293400433297428660970162107973285912633242356641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37952211795703304543171228794638816987668548416028902556288184778544936689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17912604540116351899333964438460946593375390625 : Int) * (133837978691088845580625 : Int) * (37952211795703304543171228794638816987668548416028902556288184778544936689 : Int) = (2397386784741993615914589157996841098621182737114026724233664306640625 : Int) * 11293400433297428660970162107973285912633242356641 * 3360565493082589613730129 := rfl
  have hBridge15 : (q11EdgeS002G003082P08LogP2 * (q11EdgeS002G003082P08LogY ^ 2)) = N3.frac (2397386784741993615914589157996841098621182737114026724233664306640625) (37952211795703304543171228794638816987668548416028902556288184778544936689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37952211795703304543171228794638816987668548416028902556288184778544936689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37952211795703304543171228794638816987668548416028902556288184778544936689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2397386784741993615914589157996841098621182737114026724233664306640625 : Int) * 37952211795703304543171228794638816987668548416028902556288184778544936689 = (2397386784741993615914589157996841098621182737114026724233664306640625 : Int) * 37952211795703304543171228794638816987668548416028902556288184778544936689 := rfl
  have hBridge19 : (q11EdgeS002G003082P08LogP2 * (q11EdgeS002G003082P08LogY ^ 2)) = q11EdgeS002G003082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 2 q11EdgeS002G003082P08LogP2 q11EdgeS002G003082P08LogP3 q11EdgeS002G003082P08LogP2_exact hBridge19
theorem q11EdgeS002G003082P08LogP4_exact : (q11EdgeS002G003082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P08LogP4 := by
  have hBridge1 : q11EdgeS002G003082P08LogP4 = N3.frac (320861401410596942720507926517626826116725443860407025422392819218161565208416699371337890625) (127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881) := rfl
  have hBridge2 : q11EdgeS002G003082P08LogP3 = N3.frac (2397386784741993615914589157996841098621182737114026724233664306640625) (37952211795703304543171228794638816987668548416028902556288184778544936689) := rfl
  have hBridge3 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt4 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge8 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge10 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge9.trans hBridge8
  have hInt11 : (37952211795703304543171228794638816987668548416028902556288184778544936689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2397386784741993615914589157996841098621182737114026724233664306640625 : Int) * (133837978691088845580625 : Int) * (127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881 : Int) = (320861401410596942720507926517626826116725443860407025422392819218161565208416699371337890625 : Int) * 37952211795703304543171228794638816987668548416028902556288184778544936689 * 3360565493082589613730129 := rfl
  have hBridge15 : (q11EdgeS002G003082P08LogP3 * (q11EdgeS002G003082P08LogY ^ 2)) = N3.frac (320861401410596942720507926517626826116725443860407025422392819218161565208416699371337890625) (127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320861401410596942720507926517626826116725443860407025422392819218161565208416699371337890625 : Int) * 127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881 = (320861401410596942720507926517626826116725443860407025422392819218161565208416699371337890625 : Int) * 127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881 := rfl
  have hBridge19 : (q11EdgeS002G003082P08LogP3 * (q11EdgeS002G003082P08LogY ^ 2)) = q11EdgeS002G003082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 3 q11EdgeS002G003082P08LogP3 q11EdgeS002G003082P08LogP4 q11EdgeS002G003082P08LogP3_exact hBridge19
theorem q11EdgeS002G003082P08LogP5_exact : (q11EdgeS002G003082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P08LogP5 := by
  have hBridge1 : q11EdgeS002G003082P08LogP5 = N3.frac (42943441404784378078925563117366586383526635623750088633152394116374204470459549407115674282422231259250640869140625) (428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649) := rfl
  have hBridge2 : q11EdgeS002G003082P08LogP4 = N3.frac (320861401410596942720507926517626826116725443860407025422392819218161565208416699371337890625) (127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881) := rfl
  have hBridge3 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt4 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge8 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge10 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge9.trans hBridge8
  have hInt11 : (127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320861401410596942720507926517626826116725443860407025422392819218161565208416699371337890625 : Int) * (133837978691088845580625 : Int) * (428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649 : Int) = (42943441404784378078925563117366586383526635623750088633152394116374204470459549407115674282422231259250640869140625 : Int) * 127540893346802549426262541708897903388785872806696754015662603575771279478775725765428247436802881 * 3360565493082589613730129 := rfl
  have hBridge15 : (q11EdgeS002G003082P08LogP4 * (q11EdgeS002G003082P08LogY ^ 2)) = N3.frac (42943441404784378078925563117366586383526635623750088633152394116374204470459549407115674282422231259250640869140625) (428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42943441404784378078925563117366586383526635623750088633152394116374204470459549407115674282422231259250640869140625 : Int) * 428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649 = (42943441404784378078925563117366586383526635623750088633152394116374204470459549407115674282422231259250640869140625 : Int) * 428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649 := rfl
  have hBridge19 : (q11EdgeS002G003082P08LogP4 * (q11EdgeS002G003082P08LogY ^ 2)) = q11EdgeS002G003082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 4 q11EdgeS002G003082P08LogP4 q11EdgeS002G003082P08LogP5 q11EdgeS002G003082P08LogP4_exact hBridge19
theorem q11EdgeS002G003082P08LogP6_exact : (q11EdgeS002G003082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P08LogP6 := by
  have hBridge1 : q11EdgeS002G003082P08LogP6 = N3.frac (5747463395655554033762570766400636384165166131430604498870356325567432189178820212542959747710574369728421552639772836322844028472900390625) (1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721) := rfl
  have hBridge2 : q11EdgeS002G003082P08LogP5 = N3.frac (42943441404784378078925563117366586383526635623750088633152394116374204470459549407115674282422231259250640869140625) (428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649) := rfl
  have hBridge3 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hInt4 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge8 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge10 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge9.trans hBridge8
  have hInt11 : (428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42943441404784378078925563117366586383526635623750088633152394116374204470459549407115674282422231259250640869140625 : Int) * (133837978691088845580625 : Int) * (1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721 : Int) = (5747463395655554033762570766400636384165166131430604498870356325567432189178820212542959747710574369728421552639772836322844028472900390625 : Int) * 428609525138191482602632847888331539154583447132839301938468076356265837357429817128170418122905349744045485771860503701649 * 3360565493082589613730129 := rfl
  have hBridge15 : (q11EdgeS002G003082P08LogP5 * (q11EdgeS002G003082P08LogY ^ 2)) = N3.frac (5747463395655554033762570766400636384165166131430604498870356325567432189178820212542959747710574369728421552639772836322844028472900390625) (1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5747463395655554033762570766400636384165166131430604498870356325567432189178820212542959747710574369728421552639772836322844028472900390625 : Int) * 1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721 = (5747463395655554033762570766400636384165166131430604498870356325567432189178820212542959747710574369728421552639772836322844028472900390625 : Int) * 1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721 := rfl
  have hBridge19 : (q11EdgeS002G003082P08LogP5 * (q11EdgeS002G003082P08LogY ^ 2)) = q11EdgeS002G003082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08LogY ^ 2) 5 q11EdgeS002G003082P08LogP5 q11EdgeS002G003082P08LogP6 q11EdgeS002G003082P08LogP5_exact hBridge19
def q11EdgeS002G003082P08LogPositive : QI := ⟨((317307043807 : Rat) / 1099511627776), ((317307047457 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P08LogPositive_exact : logPos q11EdgeS002G003082P08LogArgument q11EdgeS002G003082P08LogK = q11EdgeS002G003082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P08LogArgument q11EdgeS002G003082P08LogK q11EdgeS002G003082P08LogDown q11EdgeS002G003082P08LogUp q11EdgeS002G003082P08LogY q11EdgeS002G003082P08LogH0 q11EdgeS002G003082P08LogP6 q11EdgeS002G003082P08LogPositive
    q11EdgeS002G003082P08LogDown_exact q11EdgeS002G003082P08LogUp_exact q11EdgeS002G003082P08LogY_exact q11EdgeS002G003082P08LogH0_exact q11EdgeS002G003082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P08LogDown = N3.frac (733672894601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P08LogUp = N3.frac (366836447301) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082P08LogY = N3.frac (-365838733175) (1833184522377) := rfl
  have hBridge7 : q11EdgeS002G003082P08LogH0 = N3.frac (33451835317296209265118791981141619450260268247759096600942536940223070285871487689323539127086941686718656988088133988896348) (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973) := rfl
  have hBridge8 : q11EdgeS002G003082P08LogP6 = N3.frac (5747463395655554033762570766400636384165166131430604498870356325567432189178820212542959747710574369728421552639772836322844028472900390625) (1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733672894601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733672894600 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833184522377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833184522376 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365838733175 : Int) * 1 < (0 : Int) * 1833184522377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365838733174 rfl
  have hBridge16 : q11EdgeS002G003082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082P08LogY) = N3.frac (365838733175) (1833184522377) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365838733175) (1833184522377))
  have hInt18 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365838733175 : Int) * (33451835317296209265118791981141619450260268247759096600942536940223070285871487689323539127086941686718656988088133988896348 : Int) * (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 : Int) = (-12237977054858369363780756574267198549951156459795864933071266225181848735292210157114731526961032074754251195159524003747499468703944900 : Int) * 1833184522377 * 33002933435640744160402729287401528514902925429228626249262041879432469476522095918869122195463711930291502404433258785026973 := rfl
  have hBridge22 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0) = N3.frac (-12237977054858369363780756574267198549951156459795864933071266225181848735292210157114731526961032074754251195159524003747499468703944900) (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12237977054858369363780756574267198549951156459795864933071266225181848735292210157114731526961032074754251195159524003747499468703944900 : Int) * (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 : Int) = (-24475954109716738727561513148534397099902312919591729866142532450363697470584420314229463053922064149508502390319048007494998937407889800 : Int) * 1 * 60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) = N3.frac (-24475954109716738727561513148534397099902312919591729866142532450363697470584420314229463053922064149508502390319048007494998937407889800) (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2640464687447105580806794688405816831675712755105271250610334236576956498399353465924898455240698635064822873758182864876693606294151285830773571360947136947817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365838733175 : Int) * (5747463395655554033762570766400636384165166131430604498870356325567432189178820212542959747710574369728421552639772836322844028472900390625 : Int) * (2640464687447105580806794688405816831675712755105271250610334236576956498399353465924898455240698635064822873758182864876693606294151285830773571360947136947817 : Int) = (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375 : Int) * 1833184522377 * 1440370380185921047983135029609515176515834412853940557634927841894897202282279154364624956202436792435728520191986004976925548369783996079018282721 := rfl
  have hBridge32 : ((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) = N3.frac (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375) (2640464687447105580806794688405816831675712755105271250610334236576956498399353465924898455240698635064822873758182864876693606294151285830773571360947136947817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833184522377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365838733175 : Int) * (-365838733175 : Int) * (3360565493082589613730129 : Int) = (133837978691088845580625 : Int) * 1833184522377 * 1833184522377 := rfl
  have hBridge37 : (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) = N3.frac (133837978691088845580625) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082P08LogY ^ 2) = (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogY) := pow_two q11EdgeS002G003082P08LogY
  have hBridge39 : (q11EdgeS002G003082P08LogY ^ 2) = N3.frac (133837978691088845580625) (3360565493082589613730129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3360565493082589613730129 - (133837978691088845580625 : Int) * 1) * (3360565493082589613730129 : Int) = (3226727514391500768149504 : Int) * 1 * 3360565493082589613730129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2)) = N3.frac (3226727514391500768149504) (3360565493082589613730129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2640464687447105580806794688405816831675712755105271250610334236576956498399353465924898455240698635064822873758182864876693606294151285830773571360947136947817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3360565493082589613730129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2535305464304289948166363529852881008018445383634565208681084128951573171228312246525248138977894058764563085126178551697587632774498288603111179772457954312192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3226727514391500768149504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375 : Int) * 3360565493082589613730129 * (2535305464304289948166363529852881008018445383634565208681084128951573171228312246525248138977894058764563085126178551697587632774498288603111179772457954312192 : Int) = (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375 : Int) * 2640464687447105580806794688405816831675712755105271250610334236576956498399353465924898455240698635064822873758182864876693606294151285830773571360947136947817 * (3226727514391500768149504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))) = N3.frac (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375) (2535305464304289948166363529852881008018445383634565208681084128951573171228312246525248138977894058764563085126178551697587632774498288603111179772457954312192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2535305464304289948166363529852881008018445383634565208681084128951573171228312246525248138977894058764563085126178551697587632774498288603111179772457954312192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375 : Int) * (1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096 : Int) = (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375 : Int) * 1 * 2535305464304289948166363529852881008018445383634565208681084128951573171228312246525248138977894058764563085126178551697587632774498288603111179772457954312192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2)))) = N3.frac (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375) (1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G003082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G003082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G003082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((366836447301 : Int) * 1099511627776 - (733672894601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G003082P08LogUp - q11EdgeS002G003082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733672894601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733672894601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733672894601 : Int) = (1 : Int) * 1099511627776 * (733672894601 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082P08LogUp - q11EdgeS002G003082P08LogDown) / q11EdgeS002G003082P08LogDown) = N3.frac (1) (733672894601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (97609260375715163004404995899335918808710147269930760534221738964635567092290021491222053350648921262435678777357874240357123861818184111219780421239631241019392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24475954109716738727561513148534397099902312919591729866142532450363697470584420314229463053922064149508502390319048007494998937407889800 : Int) * 1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096 - (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375 : Int) * 60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821) * (97609260375715163004404995899335918808710147269930760534221738964635567092290021491222053350648921262435678777357874240357123861818184111219780421239631241019392 : Int) = (-39488617445307009244855098410745162413807555941189129147900031513921570790794187293859715984547988876988353021360699955487209255159804447005673325313171557626475 : Int) * 60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 * 1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) = N3.frac (-39488617445307009244855098410745162413807555941189129147900031513921570790794187293859715984547988876988353021360699955487209255159804447005673325313171557626475) (97609260375715163004404995899335918808710147269930760534221738964635567092290021491222053350648921262435678777357874240357123861818184111219780421239631241019392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (97609260375715163004404995899335918808710147269930760534221738964635567092290021491222053350648921262435678777357874240357123861818184111219780421239631241019392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46543722331864911558344362210910758404116700777974491374121541483228477045197497125254656482052288657396163357428490753344118052395908408746614657039466496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39488617445307009244855098410745162413807555941189129147900031513921570790794187293859715984547988876988353021360699955487209255159804447005673325313171557626475 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 97609260375715163004404995899335918808710147269930760534221738964635567092290021491222053350648921262435678777357874240357123861818184111219780421239631241019392) * (46543722331864911558344362210910758404116700777974491374121541483228477045197497125254656482052288657396163357428490753344118052395908408746614657039466496000000000000000000000 : Int) = (13432009783106586445776413295722599193569712313896784667673148093992527059921316471603319229253661384102902159014975946931385272897874399086523479577219023984833147082397058457 : Int) * 97609260375715163004404995899335918808710147269930760534221738964635567092290021491222053350648921262435678777357874240357123861818184111219780421239631241019392 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) + ((q11EdgeS002G003082P08LogK : Rat) * L2.lo)) = N3.frac (13432009783106586445776413295722599193569712313896784667673148093992527059921316471603319229253661384102902159014975946931385272897874399086523479577219023984833147082397058457) (46543722331864911558344362210910758404116700777974491374121541483228477045197497125254656482052288657396163357428490753344118052395908408746614657039466496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24475954109716738727561513148534397099902312919591729866142532450363697470584420314229463053922064149508502390319048007494998937407889800 : Int) * 1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096 + (2102644727636311686364460067911297669296797007485987900291186876706437255126896530097800639367454133973069809610101071560125884689639508724212646484375 : Int) * 60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821) * (32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464 : Int) = (-13162872373833240396287699570206103985155904956494129998352631623026263926000950001439216783162230138133472129835983091843881411633472734933729660594807999677575 : Int) * 60500466767255001252648729164692400614012065479500526926289281191463182977143789622119072713864394390966944553652730593203310818067074821 * 1267652732152144974083181764926440504009222691817282604340542064475786585614156123262624069488947029382281542563089275848793816387249144301555589886228977156096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) = N3.frac (-13162872373833240396287699570206103985155904956494129998352631623026263926000950001439216783162230138133472129835983091843881411633472734933729660594807999677575) (32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733672894601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13162872373833240396287699570206103985155904956494129998352631623026263926000950001439216783162230138133472129835983091843881411633472734933729660594807999677575 : Int) * 733672894601 + (1 : Int) * 32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464) * (32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464 : Int) = (-13162872373788893085156718010897719502998965819037163659692985274812814562314092224752301115208479846417394299062556085606017510579365957360606060843882337125511 : Int) * 32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464 * 733672894601 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) + ((q11EdgeS002G003082P08LogUp - q11EdgeS002G003082P08LogDown) / q11EdgeS002G003082P08LogDown)) = N3.frac (-13162872373788893085156718010897719502998965819037163659692985274812814562314092224752301115208479846417394299062556085606017510579365957360606060843882337125511) (32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15514574110621637186114787403636919468038900259324830458040513827742825681732499041751552160684096219132054452476163584448039350798636136248871552346488832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13162872373788893085156718010897719502998965819037163659692985274812814562314092224752301115208479846417394299062556085606017510579365957360606060843882337125511 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464) * (15514574110621637186114787403636919468038900259324830458040513827742825681732499041751552160684096219132054452476163584448039350798636136248871552346488832000000000000000000000 : Int) = (4477336645857790941781274530788892016698228962976176555476166996696102455958404706259297106151996268943399055179954442499580524766824649327168966116216462604046278713763997901 : Int) * 32536420125238387668134998633111972936236715756643586844740579654878522364096673830407351116882973754145226259119291413452374620606061370406593473746543747006464 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) + ((q11EdgeS002G003082P08LogUp - q11EdgeS002G003082P08LogDown) / q11EdgeS002G003082P08LogDown)) + ((q11EdgeS002G003082P08LogK : Rat) * L2.hi)) = N3.frac (4477336645857790941781274530788892016698228962976176555476166996696102455958404706259297106151996268943399055179954442499580524766824649327168966116216462604046278713763997901) (15514574110621637186114787403636919468038900259324830458040513827742825681732499041751552160684096219132054452476163584448039350798636136248871552346488832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46543722331864911558344362210910758404116700777974491374121541483228477045197497125254656482052288657396163357428490753344118052395908408746614657039466496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317307043807 : Int) * 46543722331864911558344362210910758404116700777974491374121541483228477045197497125254656482052288657396163357428490753344118052395908408746614657039466496000000000000000000000 ≤ (13432009783106586445776413295722599193569712313896784667673148093992527059921316471603319229253661384102902159014975946931385272897874399086523479577219023984833147082397058457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28775885252727366477948507168807915487622260428934677590889152863438024883470555939952879765881501334930681830757914989167826388299559550621304974657089212327214940010296901632 rfl
  have hInt115 : (13432009783106586445776413295722599193569712313896784667673148093992527059921316471603319229253661384102902159014975946931385272897874399086523479577219023984833147082397058457 : Int) * 1099511627776 < ((317307043807 : Int)+1) * 46543722331864911558344362210910758404116700777974491374121541483228477045197497125254656482052288657396163357428490753344118052395908408746614657039466496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17767837079137545080395855042102842916494440349039813783232388619790452161726941185301776716170787322465481526670575764176291664096348858125309682382377283672785059989703098367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) + ((q11EdgeS002G003082P08LogK : Rat) * L2.lo))) = N3.frac (317307043807) 1099511627776 := root129_rdn_cert (317307043807 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15514574110621637186114787403636919468038900259324830458040513827742825681732499041751552160684096219132054452476163584448039350798636136248871552346488832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317307047457 : Int)-1) * 15514574110621637186114787403636919468038900259324830458040513827742825681732499041751552160684096219132054452476163584448039350798636136248871552346488832000000000000000000000 < (4477336645857790941781274530788892016698228962976176555476166996696102455958404706259297106151996268943399055179954442499580524766824649327168966116216462604046278713763997901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9586941934498057354454258060691500218649637351753603400323827388667282988804610306939824909230393488622018478963291133541385039678765629376431617745544280606032908033957298175 rfl
  have hInt119 : (4477336645857790941781274530788892016698228962976176555476166996696102455958404706259297106151996268943399055179954442499580524766824649327168966116216462604046278713763997901 : Int) * 1099511627776 ≤ (317307047457 : Int) * 15514574110621637186114787403636919468038900259324830458040513827742825681732499041751552160684096219132054452476163584448039350798636136248871552346488832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5927632176123579831660529342945419249389262907571227057716686439075542692927888734811727251453702730510035973512872450906654311119870506872439934600944551393967091966042701824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) + ((q11EdgeS002G003082P08LogUp - q11EdgeS002G003082P08LogDown) / q11EdgeS002G003082P08LogDown)) + ((q11EdgeS002G003082P08LogK : Rat) * L2.hi))) = N3.frac (317307047457) 1099511627776 := root129_rup_cert (317307047457 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082P08LogPositive.lo = N3.frac (317307043807) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G003082P08LogPositive.hi = N3.frac (317307047457) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317307043807 : Int) * 1099511627776 = (317307043807 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) + ((q11EdgeS002G003082P08LogK : Rat) * L2.lo))) = q11EdgeS002G003082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317307047457 : Int) * 1099511627776 = (317307047457 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082P08LogY * q11EdgeS002G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P08LogY) * q11EdgeS002G003082P08LogP6) / ((1 : Rat) - (q11EdgeS002G003082P08LogY ^ 2))))) + ((q11EdgeS002G003082P08LogUp - q11EdgeS002G003082P08LogDown) / q11EdgeS002G003082P08LogDown)) + ((q11EdgeS002G003082P08LogK : Rat) * L2.hi))) = q11EdgeS002G003082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082P08LogValue : QI := ⟨((317307043807 : Rat) / 1099511627776), ((317307047457 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P08LogValue_exact : logI q11EdgeS002G003082P08LogArgument = q11EdgeS002G003082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P08LogArgument q11EdgeS002G003082P08LogK q11EdgeS002G003082P08LogPositive q11EdgeS002G003082P08LogValue q11EdgeS002G003082P08LogK_exact q11EdgeS002G003082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P08LogArgument = N3.frac (2102411425078519311868767409205634587416801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (2102411425078519311868767409205634587416801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2102411425078519311868767409205634587416800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P08LogPositive.lo = N3.frac (317307043807) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082P08LogPositive.hi = N3.frac (317307047457) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082P08LogValue.lo = N3.frac (317307043807) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082P08LogValue.hi = N3.frac (317307047457) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317307043807 : Int) * 1099511627776 = (317307043807 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082P08LogPositive.lo = q11EdgeS002G003082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317307047457 : Int) * 1099511627776 = (317307047457 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082P08LogPositive.hi = q11EdgeS002G003082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P08AtanMagnitude : Rat := ((1438301507526469571599 : Rat) / 183576138225000000000)
def q11EdgeS002G003082P08AtanReduced : Rat := ((183576138225000000000 : Rat) / 1438301507526469571599)
def q11EdgeS002G003082P08AtanRatio : Rat := ((-703996954626469571599 : Rat) / 5936782168330878286396)
def q11EdgeS002G003082P08AtanDown : Rat := ((-32595639169 : Rat) / 274877906944)
def q11EdgeS002G003082P08AtanUp : Rat := ((-130382556675 : Rat) / 1099511627776)
def q11EdgeS002G003082P08AtanIndex : Nat := 1
theorem q11EdgeS002G003082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P08AtanArgument = q11EdgeS002G003082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P08AtanArgument = N3.frac (1438301507526469571599) (183576138225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (0 : Int) * 183576138225000000000 ≤ (1438301507526469571599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1438301507526469571599 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P08AtanMagnitude = N3.frac (1438301507526469571599) (183576138225000000000) := rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1438301507526469571599 : Int) * 183576138225000000000 = (1438301507526469571599 : Int) * 183576138225000000000 := rfl
  have hBridge11 : q11EdgeS002G003082P08AtanArgument = q11EdgeS002G003082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P08AtanMagnitude = q11EdgeS002G003082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P08AtanMagnitude = N3.frac (1438301507526469571599) (183576138225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (1 : Int) * 183576138225000000000 < (1438301507526469571599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254725369301469571598 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183576138225000000000 * (1438301507526469571599 : Int) = (183576138225000000000 : Int) * 1 * (1438301507526469571599 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P08AtanMagnitude) = N3.frac (183576138225000000000) (1438301507526469571599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P08AtanReduced = N3.frac (183576138225000000000) (1438301507526469571599) := rfl
  have hInt14 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183576138225000000000 : Int) * 1438301507526469571599 = (183576138225000000000 : Int) * 1438301507526469571599 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P08AtanMagnitude) = q11EdgeS002G003082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P08AtanIndex_exact : atIdx q11EdgeS002G003082P08AtanReduced = q11EdgeS002G003082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P08AtanReduced = N3.frac (183576138225000000000) (1438301507526469571599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1438301507526469571599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1438301507526469571598 rfl
  have hInt12 : (1 : Int) * 1438301507526469571599 ≤ (183576138225000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30307598273530428401 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G003082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1438301507526469571599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1438301507526469571598 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (183576138225000000000 : Int) * 8 < (3 : Int) * 1438301507526469571599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2846295416779408714796 rfl
  have hBridge25 : q11EdgeS002G003082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G003082P08AtanIndex]
theorem q11EdgeS002G003082P08AtanRatio_exact : (q11EdgeS002G003082P08AtanReduced - (q11EdgeS002G003082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P08AtanReduced * ((q11EdgeS002G003082P08AtanIndex : Rat) / 4)) = q11EdgeS002G003082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P08AtanReduced = N3.frac (183576138225000000000) (1438301507526469571599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G003082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G003082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G003082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5753206030105878286396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183576138225000000000 : Int) * 4 - (1 : Int) * 1438301507526469571599) * (5753206030105878286396 : Int) = (-703996954626469571599 : Int) * 1438301507526469571599 * 4 := rfl
  have hBridge16 : (q11EdgeS002G003082P08AtanReduced - ((q11EdgeS002G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-703996954626469571599) (5753206030105878286396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183576138225000000000 : Int) * (1 : Int) * (1438301507526469571599 : Int) = (45894034556250000000 : Int) * 1438301507526469571599 * 4 := rfl
  have hBridge22 : (q11EdgeS002G003082P08AtanReduced * ((q11EdgeS002G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (45894034556250000000) (1438301507526469571599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1438301507526469571599 + (45894034556250000000 : Int) * 1) * (1438301507526469571599 : Int) = (1484195542082719571599 : Int) * 1 * 1438301507526469571599 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P08AtanReduced * ((q11EdgeS002G003082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1484195542082719571599) (1438301507526469571599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5753206030105878286396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1438301507526469571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5936782168330878286396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1484195542082719571599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-703996954626469571599 : Int) * 1438301507526469571599 * (5936782168330878286396 : Int) = (-703996954626469571599 : Int) * 5753206030105878286396 * (1484195542082719571599 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P08AtanReduced - ((q11EdgeS002G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P08AtanReduced * ((q11EdgeS002G003082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-703996954626469571599) (5936782168330878286396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P08AtanRatio = N3.frac (-703996954626469571599) (5936782168330878286396) := rfl
  have hInt35 : (5936782168330878286396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5936782168330878286396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-703996954626469571599 : Int) * 5936782168330878286396 = (-703996954626469571599 : Int) * 5936782168330878286396 := rfl
  have hBridge38 : ((q11EdgeS002G003082P08AtanReduced - ((q11EdgeS002G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P08AtanReduced * ((q11EdgeS002G003082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P08AtanDown_exact : rdn q11EdgeS002G003082P08AtanRatio = q11EdgeS002G003082P08AtanDown := by
  have hBridge1 : q11EdgeS002G003082P08AtanRatio = N3.frac (-703996954626469571599) (5936782168330878286396) := rfl
  have hInt2 : 0 < (5936782168330878286396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130382556676 : Int) * 5936782168330878286396 ≤ (-703996954626469571599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4770537771934360645872 rfl
  have hInt4 : (-703996954626469571599 : Int) * 1099511627776 < ((-130382556676 : Int)+1) * 5936782168330878286396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1166244396396517640523 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P08AtanRatio) = N3.frac (-130382556676) 1099511627776 := root129_rdn_cert (-130382556676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130382556676 : Int) * 274877906944 = (-32595639169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P08AtanRatio) = q11EdgeS002G003082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P08AtanUp_exact : rup q11EdgeS002G003082P08AtanRatio = q11EdgeS002G003082P08AtanUp := by
  have hBridge1 : q11EdgeS002G003082P08AtanRatio = N3.frac (-703996954626469571599) (5936782168330878286396) := rfl
  have hInt2 : 0 < (5936782168330878286396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130382556675 : Int)-1) * 5936782168330878286396 < (-703996954626469571599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4770537771934360645871 rfl
  have hInt4 : (-703996954626469571599 : Int) * 1099511627776 ≤ (-130382556675 : Int) * 5936782168330878286396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1166244396396517640524 rfl
  have hBridge5 : (rup q11EdgeS002G003082P08AtanRatio) = N3.frac (-130382556675) 1099511627776 := root129_rup_cert (-130382556675 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P08AtanUp = N3.frac (-130382556675) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130382556675 : Int) * 1099511627776 = (-130382556675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P08AtanRatio) = q11EdgeS002G003082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P08AtanH0 : Rat := ((8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G003082P08AtanH1 : Rat := ((37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G003082P08AtanH2 : Rat := ((295961845326918576392499106743373369820763128123659746136128016779835333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G003082P08AtanH3 : Rat := ((559079767843150046853481399841362395660581212735 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G003082P08AtanH4 : Rat := ((821574219749536734515447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G003082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P08AtanP1 : Rat := ((1062475692835647010561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G003082P08AtanP2 : Rat := ((1128854597866588136325365492683536045534721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G003082P08AtanP3 : Rat := ((1199380570979008923886537223416780902583150018575709176379188481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G003082P08AtanP4 : Rat := ((1274312703124536412544078046261829310186699230931564137317611328040708180322816547841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G003082P08AtanP5 : Rat := ((1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G003082P08AtanP6 : Rat := ((1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G003082P08AtanH6_exact : hsum (-q11EdgeS002G003082P08AtanDown ^ 2) 6 0 = q11EdgeS002G003082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge8 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (-1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P08AtanH5_exact : hsum (-q11EdgeS002G003082P08AtanDown ^ 2) 5 1 = q11EdgeS002G003082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge8 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (-1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1062475692835647010561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH6)) = q11EdgeS002G003082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P08AtanDown ^ 2) 5 0 q11EdgeS002G003082P08AtanH6 q11EdgeS002G003082P08AtanH5 q11EdgeS002G003082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1f74479fb5e4321b : q11EdgeS002G003082P08AtanH4 = N3.frac (821574219749536734515447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanH4_exact : hsum (-q11EdgeS002G003082P08AtanDown ^ 2) 4 2 = q11EdgeS002G003082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge8 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (-1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P08AtanH4 = N3.frac (821574219749536734515447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1f74479fb5e4321b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1062475692835647010561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1062475692835647010561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH5) = N3.frac (-1062475692835647010561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1062475692835647010561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821574219749536734515447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH5)) = N3.frac (821574219749536734515447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821574219749536734515447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821574219749536734515447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH5)) = q11EdgeS002G003082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P08AtanDown ^ 2) 4 1 q11EdgeS002G003082P08AtanH5 q11EdgeS002G003082P08AtanH4 q11EdgeS002G003082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed818f2e0b88bd88 : q11EdgeS002G003082P08AtanH3 = N3.frac (559079767843150046853481399841362395660581212735) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanH3_exact : hsum (-q11EdgeS002G003082P08AtanDown ^ 2) 3 3 = q11EdgeS002G003082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge8 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (-1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P08AtanH3 = N3.frac (559079767843150046853481399841362395660581212735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ed818f2e0b88bd88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P08AtanH4 = N3.frac (821574219749536734515447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1f74479fb5e4321b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1062475692835647010561 : Int) * (821574219749536734515447 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-872902638344295149371406294376811192426635767 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH4) = N3.frac (-872902638344295149371406294376811192426635767) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-872902638344295149371406294376811192426635767 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559079767843150046853481399841362395660581212735 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH4)) = N3.frac (559079767843150046853481399841362395660581212735) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559079767843150046853481399841362395660581212735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559079767843150046853481399841362395660581212735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH4)) = q11EdgeS002G003082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P08AtanDown ^ 2) 3 2 q11EdgeS002G003082P08AtanH4 q11EdgeS002G003082P08AtanH3 q11EdgeS002G003082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_90e7143fbb88835f : q11EdgeS002G003082P08AtanH2 = N3.frac (295961845326918576392499106743373369820763128123659746136128016779835333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanH2_exact : hsum (-q11EdgeS002G003082P08AtanDown ^ 2) 2 4 = q11EdgeS002G003082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge8 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (-1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P08AtanH2 = N3.frac (295961845326918576392499106743373369820763128123659746136128016779835333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_90e7143fbb88835f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P08AtanH3 = N3.frac (559079767843150046853481399841362395660581212735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ed818f2e0b88bd88
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1062475692835647010561 : Int) * (559079767843150046853481399841362395660581212735 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-594008663689543530153751308300059017705105846694024306869762732694335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH3) = N3.frac (-594008663689543530153751308300059017705105846694024306869762732694335) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-594008663689543530153751308300059017705105846694024306869762732694335 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (295961845326918576392499106743373369820763128123659746136128016779835333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH3)) = N3.frac (295961845326918576392499106743373369820763128123659746136128016779835333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (295961845326918576392499106743373369820763128123659746136128016779835333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (295961845326918576392499106743373369820763128123659746136128016779835333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH3)) = q11EdgeS002G003082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P08AtanDown ^ 2) 2 3 q11EdgeS002G003082P08AtanH3 q11EdgeS002G003082P08AtanH2 q11EdgeS002G003082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4a779c178f0205b : q11EdgeS002G003082P08AtanH1 = N3.frac (37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanH1_exact : hsum (-q11EdgeS002G003082P08AtanDown ^ 2) 1 5 = q11EdgeS002G003082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge8 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (-1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P08AtanH1 = N3.frac (37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4a779c178f0205b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P08AtanH2 = N3.frac (295961845326918576392499106743373369820763128123659746136128016779835333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_90e7143fbb88835f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1062475692835647010561 : Int) * (295961845326918576392499106743373369820763128123659746136128016779835333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-314452266666634411967831928150797273848650013208647454752758232822130704856892477727291951813 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH2) = N3.frac (-314452266666634411967831928150797273848650013208647454752758232822130704856892477727291951813) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-314452266666634411967831928150797273848650013208647454752758232822130704856892477727291951813 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH2)) = N3.frac (37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH2)) = q11EdgeS002G003082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P08AtanDown ^ 2) 1 4 q11EdgeS002G003082P08AtanH2 q11EdgeS002G003082P08AtanH1 q11EdgeS002G003082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8863a5d11cc5bcb : q11EdgeS002G003082P08AtanH0 = N3.frac (8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanH0_exact : hsum (-q11EdgeS002G003082P08AtanDown ^ 2) 0 6 = q11EdgeS002G003082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge8 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (-1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P08AtanH0 = N3.frac (8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a8863a5d11cc5bcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P08AtanH1 = N3.frac (37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4a779c178f0205b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1062475692835647010561 : Int) * (37329972575994668462273044393654511142382485901737854457003117271246835714769569852541891556667 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-39662188476215637950218185826667573493414375351112960287830637740609898337635639375799662912907229304913025278960187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH1) = N3.frac (-39662188476215637950218185826667573493414375351112960287830637740609898337635639375799662912907229304913025278960187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-39662188476215637950218185826667573493414375351112960287830637740609898337635639375799662912907229304913025278960187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH1)) = N3.frac (8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P08AtanDown ^ 2)) * q11EdgeS002G003082P08AtanH1)) = q11EdgeS002G003082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P08AtanDown ^ 2) 0 5 q11EdgeS002G003082P08AtanH1 q11EdgeS002G003082P08AtanH0 q11EdgeS002G003082P08AtanH1_exact hBridge33
theorem q11EdgeS002G003082P08AtanP0_exact : (q11EdgeS002G003082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_899c2bc0fc3d512b : q11EdgeS002G003082P08AtanP1 = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanP1_exact : (q11EdgeS002G003082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P08AtanP1 = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_899c2bc0fc3d512b
  have hBridge2 : q11EdgeS002G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge10 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1062475692835647010561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P08AtanP0 * (q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1062475692835647010561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1062475692835647010561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P08AtanP0 * (q11EdgeS002G003082P08AtanDown ^ 2)) = q11EdgeS002G003082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08AtanDown ^ 2) 0 q11EdgeS002G003082P08AtanP0 q11EdgeS002G003082P08AtanP1 q11EdgeS002G003082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_641dbc525e0bff44 : q11EdgeS002G003082P08AtanP2 = N3.frac (1128854597866588136325365492683536045534721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanP2_exact : (q11EdgeS002G003082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P08AtanP2 = N3.frac (1128854597866588136325365492683536045534721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_641dbc525e0bff44
  have hBridge2 : q11EdgeS002G003082P08AtanP1 = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_899c2bc0fc3d512b
  have hBridge3 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge10 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1062475692835647010561 : Int) * (1062475692835647010561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1128854597866588136325365492683536045534721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P08AtanP1 * (q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (1128854597866588136325365492683536045534721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1128854597866588136325365492683536045534721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1128854597866588136325365492683536045534721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P08AtanP1 * (q11EdgeS002G003082P08AtanDown ^ 2)) = q11EdgeS002G003082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08AtanDown ^ 2) 1 q11EdgeS002G003082P08AtanP1 q11EdgeS002G003082P08AtanP2 q11EdgeS002G003082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc85dcb7c21b8acc : q11EdgeS002G003082P08AtanP3 = N3.frac (1199380570979008923886537223416780902583150018575709176379188481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanP3_exact : (q11EdgeS002G003082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P08AtanP3 = N3.frac (1199380570979008923886537223416780902583150018575709176379188481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bc85dcb7c21b8acc
  have hBridge2 : q11EdgeS002G003082P08AtanP2 = N3.frac (1128854597866588136325365492683536045534721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_641dbc525e0bff44
  have hBridge3 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge10 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1128854597866588136325365492683536045534721 : Int) * (1062475692835647010561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1199380570979008923886537223416780902583150018575709176379188481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P08AtanP2 * (q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (1199380570979008923886537223416780902583150018575709176379188481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1199380570979008923886537223416780902583150018575709176379188481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1199380570979008923886537223416780902583150018575709176379188481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P08AtanP2 * (q11EdgeS002G003082P08AtanDown ^ 2)) = q11EdgeS002G003082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08AtanDown ^ 2) 2 q11EdgeS002G003082P08AtanP2 q11EdgeS002G003082P08AtanP3 q11EdgeS002G003082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05109fcc3db26c61 : q11EdgeS002G003082P08AtanP4 = N3.frac (1274312703124536412544078046261829310186699230931564137317611328040708180322816547841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanP4_exact : (q11EdgeS002G003082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P08AtanP4 = N3.frac (1274312703124536412544078046261829310186699230931564137317611328040708180322816547841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_05109fcc3db26c61
  have hBridge2 : q11EdgeS002G003082P08AtanP3 = N3.frac (1199380570979008923886537223416780902583150018575709176379188481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bc85dcb7c21b8acc
  have hBridge3 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge10 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1199380570979008923886537223416780902583150018575709176379188481 : Int) * (1062475692835647010561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1274312703124536412544078046261829310186699230931564137317611328040708180322816547841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P08AtanP3 * (q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (1274312703124536412544078046261829310186699230931564137317611328040708180322816547841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1274312703124536412544078046261829310186699230931564137317611328040708180322816547841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1274312703124536412544078046261829310186699230931564137317611328040708180322816547841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P08AtanP3 * (q11EdgeS002G003082P08AtanDown ^ 2)) = q11EdgeS002G003082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08AtanDown ^ 2) 3 q11EdgeS002G003082P08AtanP3 q11EdgeS002G003082P08AtanP4 q11EdgeS002G003082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64a34bfe3088e1b1 : q11EdgeS002G003082P08AtanP5 = N3.frac (1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanP5_exact : (q11EdgeS002G003082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P08AtanP5 = N3.frac (1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_64a34bfe3088e1b1
  have hBridge2 : q11EdgeS002G003082P08AtanP4 = N3.frac (1274312703124536412544078046261829310186699230931564137317611328040708180322816547841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_05109fcc3db26c61
  have hBridge3 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge10 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1274312703124536412544078046261829310186699230931564137317611328040708180322816547841 : Int) * (1062475692835647010561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P08AtanP4 * (q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P08AtanP4 * (q11EdgeS002G003082P08AtanDown ^ 2)) = q11EdgeS002G003082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08AtanDown ^ 2) 4 q11EdgeS002G003082P08AtanP4 q11EdgeS002G003082P08AtanP5 q11EdgeS002G003082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ba39a7aad711d9ab : q11EdgeS002G003082P08AtanP6 = N3.frac (1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanP6_exact : (q11EdgeS002G003082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P08AtanP6 = N3.frac (1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ba39a7aad711d9ab
  have hBridge2 : q11EdgeS002G003082P08AtanP5 = N3.frac (1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_64a34bfe3088e1b1
  have hBridge3 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32595639169 : Int) * (-32595639169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1062475692835647010561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P08AtanDown ^ 2) = (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanDown) := pow_two q11EdgeS002G003082P08AtanDown
  have hBridge10 : (q11EdgeS002G003082P08AtanDown ^ 2) = N3.frac (1062475692835647010561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1353926272141507987982892739935495349529063038720645408550911474072389235713072199256557353114953688748801 : Int) * (1062475692835647010561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P08AtanP5 * (q11EdgeS002G003082P08AtanDown ^ 2)) = N3.frac (1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P08AtanP5 * (q11EdgeS002G003082P08AtanDown ^ 2)) = q11EdgeS002G003082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P08AtanDown ^ 2) 5 q11EdgeS002G003082P08AtanP5 q11EdgeS002G003082P08AtanP6 q11EdgeS002G003082P08AtanP5_exact hBridge19
def q11EdgeS002G003082P08AtanSeries : QI := ⟨((-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361 : Rat) / (45045 * 2 ^ 494)), ((-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G003082P08AtanShifted : QI := ⟨((27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G003082P08AtanPositive : QI := ⟨((317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G003082P08AtanValue : QI := ⟨((1587528463557 : Rat) / 1099511627776), ((1587528463559 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1e08c61b28c0dc3a : q11EdgeS002G003082P08AtanSeries.lo = N3.frac (-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3662e7e4db743236 : q11EdgeS002G003082P08AtanSeries.hi = N3.frac (-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanSeries_exact : atser q11EdgeS002G003082P08AtanRatio = q11EdgeS002G003082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P08AtanRatio q11EdgeS002G003082P08AtanDown q11EdgeS002G003082P08AtanUp q11EdgeS002G003082P08AtanH0 q11EdgeS002G003082P08AtanP6 q11EdgeS002G003082P08AtanSeries
    q11EdgeS002G003082P08AtanDown_exact q11EdgeS002G003082P08AtanUp_exact q11EdgeS002G003082P08AtanH0_exact q11EdgeS002G003082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P08AtanDown = N3.frac (-32595639169) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G003082P08AtanUp = N3.frac (-130382556675) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P08AtanH0 = N3.frac (8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a8863a5d11cc5bcb
  have hBridge7 : q11EdgeS002G003082P08AtanP6 = N3.frac (1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ba39a7aad711d9ab
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32595639169 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32595639168 rfl
  have hBridge11 : q11EdgeS002G003082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-32595639169 : Int) * (8493334778430463766458961435860683791169166660409060333739721652616354222802229033658602372910607314157272348871859653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-276845675779237961088824991809800985810557105101118488576930683351179047034750889630031358880241336304922674801088221467197548357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanH0) = N3.frac (-276845675779237961088824991809800985810557105101118488576930683351179047034750889630031358880241336304922674801088221467197548357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G003082P08AtanDown) = N3.frac (32595639169) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32595639169) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32595639169 : Int) * (1438513754041933463290701733745147687389880234983019852630978311293881491587943423685497021746398654808288868034187216123087361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (46889275266394478464530221065959545022775347561631445958322924346400318617248112669238949059269756777357970812761824852940774709420443009 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G003082P08AtanDown) * q11EdgeS002G003082P08AtanP6) = N3.frac (46889275266394478464530221065959545022775347561631445958322924346400318617248112669238949059269756777357970812761824852940774709420443009) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (46889275266394478464530221065959545022775347561631445958322924346400318617248112669238949059269756777357970812761824852940774709420443009 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (46889275266394478464530221065959545022775347561631445958322924346400318617248112669238949059269756777357970812761824852940774709420443009 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G003082P08AtanDown) * q11EdgeS002G003082P08AtanP6) / (13 : Rat)) = N3.frac (46889275266394478464530221065959545022775347561631445958322924346400318617248112669238949059269756777357970812761824852940774709420443009) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-276845675779237961088824991809800985810557105101118488576930683351179047034750889630031358880241336304922674801088221467197548357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (46889275266394478464530221065959545022775347561631445958322924346400318617248112669238949059269756777357970812761824852940774709420443009 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanH0) - (((-q11EdgeS002G003082P08AtanDown) * q11EdgeS002G003082P08AtanP6) / (13 : Rat))) = N3.frac (-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-276845675779237961088824991809800985810557105101118488576930683351179047034750889630031358880241336304922674801088221467197548357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (46889275266394478464530221065959545022775347561631445958322924346400318617248112669238949059269756777357970812761824852940774709420443009 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-271932281967109708592123092300272692147047409194032809690470443733623886546055219349563324095364176824357455867968014910107428137735556002819334374047991 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanH0) + (((-q11EdgeS002G003082P08AtanDown) * q11EdgeS002G003082P08AtanP6) / (13 : Rat))) = N3.frac (-271932281967109708592123092300272692147047409194032809690470443733623886546055219349563324095364176824357455867968014910107428137735556002819334374047991) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-130382556675 : Int) * 274877906944 - (-32595639169 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G003082P08AtanUp - q11EdgeS002G003082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-271932281967109708592123092300272692147047409194032809690470443733623886546055219349563324095364176824357455867968014910107428137735556002819334374047991 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanH0) + (((-q11EdgeS002G003082P08AtanDown) * q11EdgeS002G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P08AtanUp - q11EdgeS002G003082P08AtanDown)) = N3.frac (-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G003082P08AtanSeries.lo = N3.frac (-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e08c61b28c0dc3a
  have hBridge53 : q11EdgeS002G003082P08AtanSeries.hi = N3.frac (-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3662e7e4db743236
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanH0) - (((-q11EdgeS002G003082P08AtanDown) * q11EdgeS002G003082P08AtanP6) / (13 : Rat))) = q11EdgeS002G003082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G003082P08AtanDown * q11EdgeS002G003082P08AtanH0) + (((-q11EdgeS002G003082P08AtanDown) * q11EdgeS002G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P08AtanUp - q11EdgeS002G003082P08AtanDown)) = q11EdgeS002G003082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c4eed8cc27d58fc0 : q11EdgeS002G003082P08AtanShifted.lo = N3.frac (27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c361ab8f10503cc1 : q11EdgeS002G003082P08AtanShifted.hi = N3.frac (27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanShifted_exact : atanS q11EdgeS002G003082P08AtanReduced = q11EdgeS002G003082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P08AtanReduced q11EdgeS002G003082P08AtanRatio q11EdgeS002G003082P08AtanIndex q11EdgeS002G003082P08AtanSeries q11EdgeS002G003082P08AtanShifted
    q11EdgeS002G003082P08AtanIndex_exact q11EdgeS002G003082P08AtanRatio_exact q11EdgeS002G003082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G003082P08AtanSeries.lo = N3.frac (-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e08c61b28c0dc3a
  have hBridge9 : q11EdgeS002G003082P08AtanSeries.hi = N3.frac (-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3662e7e4db743236
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-271932281967434651269719206036031886579034508841040642849072549654115064411775773557580853516162002741338195282435105647839867583966435571555618044100361 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G003082P08AtanSeries.lo) = N3.frac (27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-271932281965014319770625773107645857527763238682035384084572188243999584080641337958646971490165567168075761160084203851819155498694527770476233754558711 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G003082P08AtanSeries.hi) = N3.frac (27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G003082P08AtanShifted.lo = N3.frac (27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4eed8cc27d58fc0
  have hBridge21 : q11EdgeS002G003082P08AtanShifted.hi = N3.frac (27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c361ab8f10503cc1
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G003082P08AtanSeries.lo) = q11EdgeS002G003082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G003082P08AtanSeries.hi) = q11EdgeS002G003082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G003082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d093c78256104b1f : q11EdgeS002G003082P08AtanPositive.lo = N3.frac (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1862b08a8a7688e : q11EdgeS002G003082P08AtanPositive.hi = N3.frac (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P08AtanPositive_exact : atanP q11EdgeS002G003082P08AtanMagnitude = q11EdgeS002G003082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P08AtanMagnitude q11EdgeS002G003082P08AtanReduced q11EdgeS002G003082P08AtanShifted q11EdgeS002G003082P08AtanPositive
    q11EdgeS002G003082P08AtanReduced_exact q11EdgeS002G003082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P08AtanMagnitude = N3.frac (1438301507526469571599) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (1 : Int) * 183576138225000000000 < (1438301507526469571599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254725369301469571598 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P08AtanShifted.lo = N3.frac (27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4eed8cc27d58fc0
  have hBridge24 : q11EdgeS002G003082P08AtanShifted.hi = N3.frac (27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c361ab8f10503cc1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (27892602113431816230344926977295800453895543945503531203223527650016783973844781503988169132285653304820026890231049737463149374537493892343747840496427140757750093497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P08AtanShifted.hi) = N3.frac (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (27892602113200995431118047697560012823291560617811477037992507777328415343320572961755135440369978786267262256265410831009526564247553675107614954723119437232662309191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P08AtanShifted.lo) = N3.frac (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P08AtanPositive.lo = N3.frac (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d093c78256104b1f
  have hBridge46 : q11EdgeS002G003082P08AtanPositive.hi = N3.frac (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1862b08a8a7688e
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P08AtanShifted.hi) = q11EdgeS002G003082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P08AtanShifted.lo) = q11EdgeS002G003082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P08AtanValue_exact : atanI q11EdgeS002G003082P08AtanArgument = q11EdgeS002G003082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P08AtanArgument q11EdgeS002G003082P08AtanMagnitude q11EdgeS002G003082P08AtanPositive q11EdgeS002G003082P08AtanValue
    q11EdgeS002G003082P08AtanMagnitude_exact q11EdgeS002G003082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P08AtanArgument = N3.frac (1438301507526469571599) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (0 : Int) * 183576138225000000000 ≤ (1438301507526469571599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1438301507526469571599 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P08AtanPositive.lo = N3.frac (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d093c78256104b1f
  have hBridge10 : q11EdgeS002G003082P08AtanPositive.hi = N3.frac (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1862b08a8a7688e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1587528463557 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142792341584686937746496840826096821080485581086334980174400035068903893702561916318029025778766148753191690113805781872749043883024694223915887304117645503177601056768 rfl
  have hInt13 : (317238750109435448069837067280055932648447431401716272098584447026363033067681977950748033043627909342979775323644200697564766095164572520330198957032658497519257839943 : Int) * 1099511627776 < ((1587528463557 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76925101304350359226290732948955016798335674126701934654429223128478715633588618616844706115757282248205816311762595202759478092715213294243239223882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P08AtanPositive.lo) = N3.frac (1587528463557) 1099511627776 := root129_rdn_cert (1587528463557 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1587528463559 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 176865052586062376377180148678500797950284695972233655430931974400245389276032019369335322647278927710214965575491782495476860999726995008338852897181535917718963748863 rfl
  have hInt17 : (317238750109666268870162533774236906763915352598283585453209573175116586272350332783967979782224336536206908617082456759025376437582354622943874452684665738635141256889 : Int) * 1099511627776 ≤ (1587528463559 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42852390302974920595607425096551039928536559240803259397897283797137220060118515565538409247244503291182540850076594580031660976012912509820273630818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS002G003082P08AtanPositive.hi) = N3.frac (1587528463559) 1099511627776 := root129_rup_cert (1587528463559 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P08AtanValue.lo = N3.frac (1587528463557) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G003082P08AtanValue.hi = N3.frac (1587528463559) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587528463557 : Int) * 1099511627776 = (1587528463557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P08AtanPositive.lo) = q11EdgeS002G003082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587528463559 : Int) * 1099511627776 = (1587528463559 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P08AtanPositive.hi) = q11EdgeS002G003082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P08 : EV := ⟨⟨((-845964914341 : Rat) / 1099511627776), ((-845964912249 : Rat) / 1099511627776)⟩, ⟨((317307043807 : Rat) / 2199023255552), ((317307047457 : Rat) / 2199023255552)⟩, ⟨((1587528463557 : Rat) / 1099511627776), ((1587528463559 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G003082P08AtU_exact : edge q11EdgeS002G003082P08U q11EdgeS002G003082Y = q11EdgeS002G003082P08 := by
  refine q11Edge082_exact q11EdgeS002G003082P08U q11EdgeS002G003082Y q11EdgeS002G003082P08LogArgument q11EdgeS002G003082P08AtanArgument q11EdgeS002G003082P08LogValue q11EdgeS002G003082P08AtanValue q11EdgeS002G003082P08
    q11EdgeS002G003082P08LogArgument_exact q11EdgeS002G003082P08AtanArgument_exact q11EdgeS002G003082P08LogValue_exact q11EdgeS002G003082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P08U = N3.frac (1438301507526469571599) (1255141045903107005000) := rfl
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
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (1438301507526469571599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1438301507526469571599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P08LogValue.lo = N3.frac (317307043807) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082P08LogValue.hi = N3.frac (317307047457) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317307043807 : Int) * (2199023255552 : Int) = (317307043807 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.lo) = N3.frac (317307043807) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317307047457 : Int) * (2199023255552 : Int) = (317307047457 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.hi) = N3.frac (317307047457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P08AtanValue.lo = N3.frac (1587528463557) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G003082P08AtanValue.hi = N3.frac (1587528463559) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317307043807 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881716211745 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1881716211745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1438301507526469571599 : Int) * (-1881716211745 : Int) * (552016869787758527617383268352000 : Int) = (-541295052817966185516656664446051 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.lo) - (1 : Rat))) = N3.frac (-541295052817966185516656664446051) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (1587528463557 : Int) * (4312631795216863497010806784 : Int) = (910726077068942834894765625 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P08AtanValue.lo) = N3.frac (910726077068942834894765625) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-541295052817966185516656664446051 : Int) * 4312631795216863497010806784 + (910726077068942834894765625 : Int) * 552016869787758527617383268352000) * (552016869787758527617383268352000 : Int) = (-424722114953141502650126664446051 : Int) * 552016869787758527617383268352000 * 4312631795216863497010806784 := rfl
  have hBridge57 : ((q11EdgeS002G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P08AtanValue.lo)) = N3.frac (-424722114953141502650126664446051) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317307047457 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881716208095 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881716208095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1438301507526469571599 : Int) * (-1881716208095 : Int) * (552016869787758527617383268352000 : Int) = (-541295051768006085022333877178781 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.hi) - (1 : Rat))) = N3.frac (-541295051768006085022333877178781) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (1587528463559 : Int) * (4312631795216863497010806784 : Int) = (910726077070090185758671875 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P08AtanValue.hi) = N3.frac (910726077070090185758671875) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-541295051768006085022333877178781 : Int) * 4312631795216863497010806784 + (910726077070090185758671875 : Int) * 552016869787758527617383268352000) * (552016869787758527617383268352000 : Int) = (-424722113903034541245223877178781 : Int) * 552016869787758527617383268352000 * 4312631795216863497010806784 := rfl
  have hBridge77 : ((q11EdgeS002G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P08AtanValue.hi)) = N3.frac (-424722113903034541245223877178781) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (552016869787758527617383268352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-845964914341 : Int) * 552016869787758527617383268352000 ≤ (-424722114953141502650126664446051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194090122528532796307415890919424 rfl
  have hInt80 : (-424722114953141502650126664446051 : Int) * 1099511627776 < ((-845964914341 : Int)+1) * 552016869787758527617383268352000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357926747259225731309967377432575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P08AtanValue.lo))) = N3.frac (-845964914341) 1099511627776 := root129_rdn_cert (-845964914341 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552016869787758527617383268352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-845964912249 : Int)-1) * 552016869787758527617383268352000 < (-424722113903034541245223877178781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531629869539323003634486234578943 rfl
  have hInt84 : (-424722113903034541245223877178781 : Int) * 1099511627776 ≤ (-845964912249 : Int) * 552016869787758527617383268352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20387000248435523982897033773056 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P08AtanValue.hi))) = N3.frac (-845964912249) 1099511627776 := root129_rup_cert (-845964912249 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P08.g.lo = N3.frac (-845964914341) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-845964914341 : Int) * 1099511627776 = (-845964914341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P08AtanValue.lo))) = q11EdgeS002G003082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P08.g.hi = N3.frac (-845964912249) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-845964912249 : Int) * 1099511627776 = (-845964912249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P08AtanValue.hi))) = q11EdgeS002G003082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P08.l.lo = N3.frac (317307043807) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317307043807 : Int) * 2199023255552 = (317307043807 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.lo) = q11EdgeS002G003082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P08.l.hi = N3.frac (317307047457) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317307047457 : Int) * 2199023255552 = (317307047457 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P08LogValue.hi) = q11EdgeS002G003082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P08.a.lo = N3.frac (1587528463557) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1587528463557 : Int) * 1099511627776 = (1587528463557 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G003082P08AtanValue.lo = q11EdgeS002G003082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P08.a.hi = N3.frac (1587528463559) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1587528463559 : Int) * 1099511627776 = (1587528463559 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G003082P08AtanValue.hi = q11EdgeS002G003082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P08_exact : edge (q11EdgeS002G003082X - pinnedEdge 8) q11EdgeS002G003082Y = q11EdgeS002G003082P08 := by
  rw [q11EdgeS002G003082P08U_exact]
  exact q11EdgeS002G003082P08AtU_exact

end Li2Lean.P0.Q11Data
end
