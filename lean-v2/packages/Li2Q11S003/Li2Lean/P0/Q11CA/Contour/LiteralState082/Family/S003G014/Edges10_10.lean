/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G014.Coordinates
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
def q11EdgeS003G014082F01U : Rat := ((785081660141392180789 : Rat) / 202816461802779805000)
def q11EdgeS003G014082F01LogArgument : Rat := ((619307174558355931109788208268269260662521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082F01AtanArgument : Rat := ((785081660141392180789 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082F01U_exact : q11EdgeS003G014082X + frequencyEdge 1 = q11EdgeS003G014082F01U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 2 + (3 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (785081660141392180789 : Int) * 202816461802779805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G014082X + frequencyEdge 1) = N3.frac (785081660141392180789) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082F01U = N3.frac (785081660141392180789) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (785081660141392180789 : Int) * 202816461802779805000 = (785081660141392180789 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X + frequencyEdge 1) = q11EdgeS003G014082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082F01LogArgument_exact : q11EdgeS003G014082F01U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082F01LogArgument := by
  have hBridge1 : q11EdgeS003G014082F01U = N3.frac (785081660141392180789) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (785081660141392180789 : Int) * (785081660141392180789 : Int) * (41134517178198439669195625315838025000000 : Int) = (616353213090364416029688208268269260662521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082F01U * q11EdgeS003G014082F01U) = N3.frac (616353213090364416029688208268269260662521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01U ^ 2) = (q11EdgeS003G014082F01U * q11EdgeS003G014082F01U) := pow_two q11EdgeS003G014082F01U
  have hBridge8 : (q11EdgeS003G014082F01U ^ 2) = N3.frac (616353213090364416029688208268269260662521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((616353213090364416029688208268269260662521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (619307174558355931109788208268269260662521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082F01U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (619307174558355931109788208268269260662521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082F01LogArgument = N3.frac (619307174558355931109788208268269260662521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619307174558355931109788208268269260662521 : Int) * 41134517178198439669195625315838025000000 = (619307174558355931109788208268269260662521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082F01U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082F01AtanArgument_exact : q11EdgeS003G014082F01U / q11EdgeS003G014082Y = q11EdgeS003G014082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G014082F01U = N3.frac (785081660141392180789) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (785081660141392180789 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (785081660141392180789 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082F01U / q11EdgeS003G014082Y) = N3.frac (785081660141392180789) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082F01AtanArgument = N3.frac (785081660141392180789) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785081660141392180789 : Int) * 54350358490000000000 = (785081660141392180789 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082F01U / q11EdgeS003G014082Y) = q11EdgeS003G014082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082F01LogK : Int := 4
def q11EdgeS003G014082F01LogDown : Rat := ((1034616859367 : Rat) / 1099511627776)
def q11EdgeS003G014082F01LogUp : Rat := ((129327107421 : Rat) / 137438953472)
def q11EdgeS003G014082F01LogY : Rat := ((-64894768409 : Rat) / 2134128487143)
theorem q11EdgeS003G014082F01LogK_exact : logRed q11EdgeS003G014082F01LogArgument = q11EdgeS003G014082F01LogK := by
  have hBridge1 : q11EdgeS003G014082F01LogArgument = N3.frac (619307174558355931109788208268269260662521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (505036806413179520844413848363233039881 : Int) * 619307174558355931109788208268269260662521 + (-7603660844559353484669279934693799210595 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082F01LogArgument.num = (619307174558355931109788208268269260662521 : Int) ∧ q11EdgeS003G014082F01LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (505036806413179520844413848363233039881) (-7603660844559353484669279934693799210595) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 619307174558355931109788208268269260662521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (619307174558355931109788208268269260662521 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 619307174558355931109788208268269260662521 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (658152274851175034707130005053408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (619307174558355931109788208268269260662521 : Int) * 1 * (658152274851175034707130005053408400000000 : Int) = (619307174558355931109788208268269260662521 : Int) * 41134517178198439669195625315838025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082F01LogArgument / pow2z (4 : Int)) = N3.frac (619307174558355931109788208268269260662521) (658152274851175034707130005053408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (658152274851175034707130005053408400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658152274851175034707130005053408399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (619307174558355931109788208268269260662521 : Int) * 3 ≤ (4 : Int) * 658152274851175034707130005053408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774687575729632345499155395408825818012437 rfl
  have hBridge42 : (q11EdgeS003G014082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (658152274851175034707130005053408400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658152274851175034707130005053408399999999 rfl
  have hInt45 : (2 : Int) * 658152274851175034707130005053408400000000 ≤ (619307174558355931109788208268269260662521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541616973972717723915104614697990981987563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G014082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 619307174558355931109788208268269260662521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G014082F01LogDown_exact : rdn (q11EdgeS003G014082F01LogArgument / pow2z q11EdgeS003G014082F01LogK) = q11EdgeS003G014082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogArgument = N3.frac (619307174558355931109788208268269260662521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (658152274851175034707130005053408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (619307174558355931109788208268269260662521 : Int) * 1 * (658152274851175034707130005053408400000000 : Int) = (619307174558355931109788208268269260662521 : Int) * 41134517178198439669195625315838025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F01LogArgument / pow2z q11EdgeS003G014082F01LogK) = N3.frac (619307174558355931109788208268269260662521) (658152274851175034707130005053408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (658152274851175034707130005053408400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1034616859367 : Int) * 658152274851175034707130005053408400000000 ≤ (619307174558355931109788208268269260662521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244011978619282569126998974496026105783296 rfl
  have hInt18 : (619307174558355931109788208268269260662521 : Int) * 1099511627776 < ((1034616859367 : Int)+1) * 658152274851175034707130005053408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414140296231892465580131030557382294216703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082F01LogArgument / pow2z q11EdgeS003G014082F01LogK)) = N3.frac (1034616859367) 1099511627776 := root129_rdn_cert (1034616859367 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F01LogDown = N3.frac (1034616859367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1034616859367 : Int) * 1099511627776 = (1034616859367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082F01LogArgument / pow2z q11EdgeS003G014082F01LogK)) = q11EdgeS003G014082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F01LogUp_exact : rup (q11EdgeS003G014082F01LogArgument / pow2z q11EdgeS003G014082F01LogK) = q11EdgeS003G014082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogArgument = N3.frac (619307174558355931109788208268269260662521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (658152274851175034707130005053408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (619307174558355931109788208268269260662521 : Int) * 1 * (658152274851175034707130005053408400000000 : Int) = (619307174558355931109788208268269260662521 : Int) * 41134517178198439669195625315838025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F01LogArgument / pow2z q11EdgeS003G014082F01LogK) = N3.frac (619307174558355931109788208268269260662521) (658152274851175034707130005053408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (658152274851175034707130005053408400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1034616859368 : Int)-1) * 658152274851175034707130005053408400000000 < (619307174558355931109788208268269260662521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244011978619282569126998974496026105783295 rfl
  have hInt18 : (619307174558355931109788208268269260662521 : Int) * 1099511627776 ≤ (1034616859368 : Int) * 658152274851175034707130005053408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 414140296231892465580131030557382294216704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082F01LogArgument / pow2z q11EdgeS003G014082F01LogK)) = N3.frac (1034616859368) 1099511627776 := root129_rup_cert (1034616859368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F01LogUp = N3.frac (129327107421) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1034616859368 : Int) * 137438953472 = (129327107421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082F01LogArgument / pow2z q11EdgeS003G014082F01LogK)) = q11EdgeS003G014082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F01LogY_exact : logCoordinate q11EdgeS003G014082F01LogDown = q11EdgeS003G014082F01LogY := by
  have hBridge1 : q11EdgeS003G014082F01LogDown = N3.frac (1034616859367) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1034616859367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-64894768409 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082F01LogDown - (1 : Rat)) = N3.frac (-64894768409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1034616859367 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2134128487143 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082F01LogDown + (1 : Rat)) = N3.frac (2134128487143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-64894768409 : Int) * 1099511627776 * (2134128487143 : Int) = (-64894768409 : Int) * 1099511627776 * (2134128487143 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082F01LogDown - (1 : Rat)) / (q11EdgeS003G014082F01LogDown + (1 : Rat))) = N3.frac (-64894768409) (2134128487143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082F01LogDown = ((q11EdgeS003G014082F01LogDown - (1 : Rat)) / (q11EdgeS003G014082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082F01LogDown = N3.frac (-64894768409) (2134128487143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt23 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-64894768409 : Int) * 2134128487143 = (-64894768409 : Int) * 2134128487143 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082F01LogDown = q11EdgeS003G014082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082F01LogH0 : Rat := ((251581681334728920619403895073517837360036027703478661648720708078031919681805104378175148618266901117180859916525536346131396 : Rat) / 251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955)
def q11EdgeS003G014082F01LogH1 : Rat := ((18417206555403013100202399821677856950566759734227110721126254384238964310140973877122272189921022361 : Rat) / 55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795)
def q11EdgeS003G014082F01LogH2 : Rat := ((2426497210928042413082349797445124328122907263134210658435421216086406403616 : Rat) / 12124472494108266429431188969744250802085053141248841560810058399658218188955)
def q11EdgeS003G014082F01LogH3 : Rat := ((76114279262405243855316801927225319216301996007965 : Rat) / 532416765041623781758087352203634045648661113871759)
def q11EdgeS003G014082F01LogH4 : Rat := ((1856942606469988473290684 : Rat) / 16699849465329323026442313)
def q11EdgeS003G014082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F01LogP1 : Rat := ((4211330966857744391281 : Rat) / 4554504399635269916302449)
def q11EdgeS003G014082F01LogP2 : Rat := ((17735308512414984188564716855666013228820961 : Rat) / 20743510326297030458107299436505222557740043397601)
def q11EdgeS003G014082F01LogP3 : Rat := ((74689253945108979759865103433372116844736721581973454558278441041 : Rat) / 94476409044999478670892381582422733522740673827913051123195260257077024849)
def q11EdgeS003G014082F01LogP4 : Rat := ((314541168030539399367766683703085356168341839219632422213309246528959831756018192963521 : Rat) / 430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201)
def q11EdgeS003G014082F01LogP5 : Rat := ((1324636961278615728945686412070723300538212108147230744249063071297463077644860985914305293923142917583460401 : Rat) / 1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249)
def q11EdgeS003G014082F01LogP6 : Rat := ((5578484654876977296943871535145703101006612605458105684786115904093833251672084191160267832137194702428914686407068959169313163681 : Rat) / 8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801)
theorem q11EdgeS003G014082F01LogH6_exact : hsum (q11EdgeS003G014082F01LogY ^ 2) 6 0 = q11EdgeS003G014082F01LogH6 := by
  have hBridge1 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt2 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge6 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge8 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082F01LogH5_exact : hsum (q11EdgeS003G014082F01LogY ^ 2) 5 1 = q11EdgeS003G014082F01LogH5 := by
  have hBridge1 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt2 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge6 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge8 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4211330966857744391281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4554504399635269916302449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH6)) = q11EdgeS003G014082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 5 0 q11EdgeS003G014082F01LogH6 q11EdgeS003G014082F01LogH5 q11EdgeS003G014082F01LogH6_exact hBridge32
theorem q11EdgeS003G014082F01LogH4_exact : hsum (q11EdgeS003G014082F01LogY ^ 2) 4 2 = q11EdgeS003G014082F01LogH4 := by
  have hBridge1 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt2 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge6 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge8 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogH4 = N3.frac (1856942606469988473290684) (16699849465329323026442313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50099548395987969079326939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4211330966857744391281 : Int) * (1 : Int) * (50099548395987969079326939 : Int) = (4211330966857744391281 : Int) * 4554504399635269916302449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH5) = N3.frac (4211330966857744391281) (50099548395987969079326939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50099548395987969079326939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16699849465329323026442313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50099548395987969079326939 + (4211330966857744391281 : Int) * 9) * (16699849465329323026442313 : Int) = (1856942606469988473290684 : Int) * 9 * 50099548395987969079326939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH5)) = N3.frac (1856942606469988473290684) (16699849465329323026442313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16699849465329323026442313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16699849465329323026442313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1856942606469988473290684 : Int) * 16699849465329323026442313 = (1856942606469988473290684 : Int) * 16699849465329323026442313 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH5)) = q11EdgeS003G014082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 4 1 q11EdgeS003G014082F01LogH5 q11EdgeS003G014082F01LogH4 q11EdgeS003G014082F01LogH5_exact hBridge32
theorem q11EdgeS003G014082F01LogH3_exact : hsum (q11EdgeS003G014082F01LogY ^ 2) 3 3 = q11EdgeS003G014082F01LogH3 := by
  have hBridge1 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt2 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge6 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge8 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogH3 = N3.frac (76114279262405243855316801927225319216301996007965) (532416765041623781758087352203634045648661113871759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F01LogH4 = N3.frac (1856942606469988473290684) (16699849465329323026442313) := rfl
  have hInt19 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16699849465329323026442313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76059537863089111679726764600519149378380159124537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4211330966857744391281 : Int) * (1856942606469988473290684 : Int) * (76059537863089111679726764600519149378380159124537 : Int) = (7820199902304596512862475243738548274548126204 : Int) * 4554504399635269916302449 * 16699849465329323026442313 := rfl
  have hBridge23 : ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH4) = N3.frac (7820199902304596512862475243738548274548126204) (76059537863089111679726764600519149378380159124537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76059537863089111679726764600519149378380159124537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (532416765041623781758087352203634045648661113871759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76059537863089111679726764600519149378380159124537 + (7820199902304596512862475243738548274548126204 : Int) * 7) * (532416765041623781758087352203634045648661113871759 : Int) = (76114279262405243855316801927225319216301996007965 : Int) * 7 * 76059537863089111679726764600519149378380159124537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH4)) = N3.frac (76114279262405243855316801927225319216301996007965) (532416765041623781758087352203634045648661113871759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (532416765041623781758087352203634045648661113871759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (532416765041623781758087352203634045648661113871759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76114279262405243855316801927225319216301996007965 : Int) * 532416765041623781758087352203634045648661113871759 = (76114279262405243855316801927225319216301996007965 : Int) * 532416765041623781758087352203634045648661113871759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH4)) = q11EdgeS003G014082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 3 2 q11EdgeS003G014082F01LogH4 q11EdgeS003G014082F01LogH3 q11EdgeS003G014082F01LogH4_exact hBridge32
theorem q11EdgeS003G014082F01LogH2_exact : hsum (q11EdgeS003G014082F01LogY ^ 2) 2 4 = q11EdgeS003G014082F01LogH2 := by
  have hBridge1 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt2 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge6 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge8 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogH2 = N3.frac (2426497210928042413082349797445124328122907263134210658435421216086406403616) (12124472494108266429431188969744250802085053141248841560810058399658218188955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F01LogH3 = N3.frac (76114279262405243855316801927225319216301996007965) (532416765041623781758087352203634045648661113871759) := rfl
  have hInt19 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (532416765041623781758087352203634045648661113871759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2424894498821653285886237793948850160417010628249768312162011679931643637791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4211330966857744391281 : Int) * (76114279262405243855316801927225319216301996007965 : Int) * (2424894498821653285886237793948850160417010628249768312162011679931643637791 : Int) = (320542421277825439222400699254833541179326976888469254681907230952553165 : Int) * 4554504399635269916302449 * 532416765041623781758087352203634045648661113871759 := rfl
  have hBridge23 : ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH3) = N3.frac (320542421277825439222400699254833541179326976888469254681907230952553165) (2424894498821653285886237793948850160417010628249768312162011679931643637791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2424894498821653285886237793948850160417010628249768312162011679931643637791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12124472494108266429431188969744250802085053141248841560810058399658218188955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2424894498821653285886237793948850160417010628249768312162011679931643637791 + (320542421277825439222400699254833541179326976888469254681907230952553165 : Int) * 5) * (12124472494108266429431188969744250802085053141248841560810058399658218188955 : Int) = (2426497210928042413082349797445124328122907263134210658435421216086406403616 : Int) * 5 * 2424894498821653285886237793948850160417010628249768312162011679931643637791 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH3)) = N3.frac (2426497210928042413082349797445124328122907263134210658435421216086406403616) (12124472494108266429431188969744250802085053141248841560810058399658218188955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12124472494108266429431188969744250802085053141248841560810058399658218188955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12124472494108266429431188969744250802085053141248841560810058399658218188955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2426497210928042413082349797445124328122907263134210658435421216086406403616 : Int) * 12124472494108266429431188969744250802085053141248841560810058399658218188955 = (2426497210928042413082349797445124328122907263134210658435421216086406403616 : Int) * 12124472494108266429431188969744250802085053141248841560810058399658218188955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH3)) = q11EdgeS003G014082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 2 3 q11EdgeS003G014082F01LogH3 q11EdgeS003G014082F01LogH2 q11EdgeS003G014082F01LogH3_exact hBridge32
theorem q11EdgeS003G014082F01LogH1_exact : hsum (q11EdgeS003G014082F01LogY ^ 2) 1 5 = q11EdgeS003G014082F01LogH1 := by
  have hBridge1 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt2 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge6 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge8 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogH1 = N3.frac (18417206555403013100202399821677856950566759734227110721126254384238964310140973877122272189921022361) (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F01LogH2 = N3.frac (2426497210928042413082349797445124328122907263134210658435421216086406403616) (12124472494108266429431188969744250802085053141248841560810058399658218188955) := rfl
  have hInt19 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12124472494108266429431188969744250802085053141248841560810058399658218188955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4211330966857744391281 : Int) * (2426497210928042413082349797445124328122907263134210658435421216086406403616 : Int) * (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 : Int) = (10218782845375212985107581210726750246678625827010558759605405691984173198049622598824386317272096 : Int) * 4554504399635269916302449 * 12124472494108266429431188969744250802085053141248841560810058399658218188955 := rfl
  have hBridge23 : ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH2) = N3.frac (10218782845375212985107581210726750246678625827010558759605405691984173198049622598824386317272096) (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 + (10218782845375212985107581210726750246678625827010558759605405691984173198049622598824386317272096 : Int) * 3) * (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 : Int) = (18417206555403013100202399821677856950566759734227110721126254384238964310140973877122272189921022361 : Int) * 3 * 55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH2)) = N3.frac (18417206555403013100202399821677856950566759734227110721126254384238964310140973877122272189921022361) (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18417206555403013100202399821677856950566759734227110721126254384238964310140973877122272189921022361 : Int) * 55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 = (18417206555403013100202399821677856950566759734227110721126254384238964310140973877122272189921022361 : Int) * 55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH2)) = q11EdgeS003G014082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 1 4 q11EdgeS003G014082F01LogH2 q11EdgeS003G014082F01LogH1 q11EdgeS003G014082F01LogH2_exact hBridge32
theorem q11EdgeS003G014082F01LogH0_exact : hsum (q11EdgeS003G014082F01LogY ^ 2) 0 6 = q11EdgeS003G014082F01LogH0 := by
  have hBridge1 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt2 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge6 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge8 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F01LogH0 = N3.frac (251581681334728920619403895073517837360036027703478661648720708078031919681805104378175148618266901117180859916525536346131396) (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F01LogH1 = N3.frac (18417206555403013100202399821677856950566759734227110721126254384238964310140973877122272189921022361) (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795) := rfl
  have hInt19 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4211330966857744391281 : Int) * (18417206555403013100202399821677856950566759734227110721126254384238964310140973877122272189921022361 : Int) * (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 : Int) = (77560952289784159304546627509811213145380582877173041692776799910438640756622119036765857575223800414809132874501134434441 : Int) * 4554504399635269916302449 * 55220963317672913661651876721401390600960243325200300487099946935640940410828772763570343410811250795 := rfl
  have hBridge23 : ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH1) = N3.frac (77560952289784159304546627509811213145380582877173041692776799910438640756622119036765857575223800414809132874501134434441) (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 + (77560952289784159304546627509811213145380582877173041692776799910438640756622119036765857575223800414809132874501134434441 : Int) * 1) * (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 : Int) = (251581681334728920619403895073517837360036027703478661648720708078031919681805104378175148618266901117180859916525536346131396 : Int) * 1 * 251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH1)) = N3.frac (251581681334728920619403895073517837360036027703478661648720708078031919681805104378175148618266901117180859916525536346131396) (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251581681334728920619403895073517837360036027703478661648720708078031919681805104378175148618266901117180859916525536346131396 : Int) * 251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 = (251581681334728920619403895073517837360036027703478661648720708078031919681805104378175148618266901117180859916525536346131396 : Int) * 251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F01LogY ^ 2) * q11EdgeS003G014082F01LogH1)) = q11EdgeS003G014082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 0 5 q11EdgeS003G014082F01LogH1 q11EdgeS003G014082F01LogH0 q11EdgeS003G014082F01LogH1_exact hBridge32
theorem q11EdgeS003G014082F01LogP0_exact : (q11EdgeS003G014082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F01LogP0 := by
  have hBridge1 : q11EdgeS003G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082F01LogP1_exact : (q11EdgeS003G014082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F01LogP1 := by
  have hBridge1 : q11EdgeS003G014082F01LogP1 = N3.frac (4211330966857744391281) (4554504399635269916302449) := rfl
  have hBridge2 : q11EdgeS003G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt4 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge8 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge10 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4211330966857744391281 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 1 * 4554504399635269916302449 := rfl
  have hBridge15 : (q11EdgeS003G014082F01LogP0 * (q11EdgeS003G014082F01LogY ^ 2)) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4211330966857744391281 : Int) * 4554504399635269916302449 = (4211330966857744391281 : Int) * 4554504399635269916302449 := rfl
  have hBridge19 : (q11EdgeS003G014082F01LogP0 * (q11EdgeS003G014082F01LogY ^ 2)) = q11EdgeS003G014082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 0 q11EdgeS003G014082F01LogP0 q11EdgeS003G014082F01LogP1 q11EdgeS003G014082F01LogP0_exact hBridge19
theorem q11EdgeS003G014082F01LogP2_exact : (q11EdgeS003G014082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F01LogP2 := by
  have hBridge1 : q11EdgeS003G014082F01LogP2 = N3.frac (17735308512414984188564716855666013228820961) (20743510326297030458107299436505222557740043397601) := rfl
  have hBridge2 : q11EdgeS003G014082F01LogP1 = N3.frac (4211330966857744391281) (4554504399635269916302449) := rfl
  have hBridge3 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt4 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge8 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge10 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge9.trans hBridge8
  have hInt11 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20743510326297030458107299436505222557740043397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4211330966857744391281 : Int) * (4211330966857744391281 : Int) * (20743510326297030458107299436505222557740043397601 : Int) = (17735308512414984188564716855666013228820961 : Int) * 4554504399635269916302449 * 4554504399635269916302449 := rfl
  have hBridge15 : (q11EdgeS003G014082F01LogP1 * (q11EdgeS003G014082F01LogY ^ 2)) = N3.frac (17735308512414984188564716855666013228820961) (20743510326297030458107299436505222557740043397601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20743510326297030458107299436505222557740043397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20743510326297030458107299436505222557740043397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17735308512414984188564716855666013228820961 : Int) * 20743510326297030458107299436505222557740043397601 = (17735308512414984188564716855666013228820961 : Int) * 20743510326297030458107299436505222557740043397601 := rfl
  have hBridge19 : (q11EdgeS003G014082F01LogP1 * (q11EdgeS003G014082F01LogY ^ 2)) = q11EdgeS003G014082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 1 q11EdgeS003G014082F01LogP1 q11EdgeS003G014082F01LogP2 q11EdgeS003G014082F01LogP1_exact hBridge19
theorem q11EdgeS003G014082F01LogP3_exact : (q11EdgeS003G014082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F01LogP3 := by
  have hBridge1 : q11EdgeS003G014082F01LogP3 = N3.frac (74689253945108979759865103433372116844736721581973454558278441041) (94476409044999478670892381582422733522740673827913051123195260257077024849) := rfl
  have hBridge2 : q11EdgeS003G014082F01LogP2 = N3.frac (17735308512414984188564716855666013228820961) (20743510326297030458107299436505222557740043397601) := rfl
  have hBridge3 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt4 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge8 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge10 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge9.trans hBridge8
  have hInt11 : (20743510326297030458107299436505222557740043397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94476409044999478670892381582422733522740673827913051123195260257077024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17735308512414984188564716855666013228820961 : Int) * (4211330966857744391281 : Int) * (94476409044999478670892381582422733522740673827913051123195260257077024849 : Int) = (74689253945108979759865103433372116844736721581973454558278441041 : Int) * 20743510326297030458107299436505222557740043397601 * 4554504399635269916302449 := rfl
  have hBridge15 : (q11EdgeS003G014082F01LogP2 * (q11EdgeS003G014082F01LogY ^ 2)) = N3.frac (74689253945108979759865103433372116844736721581973454558278441041) (94476409044999478670892381582422733522740673827913051123195260257077024849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94476409044999478670892381582422733522740673827913051123195260257077024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94476409044999478670892381582422733522740673827913051123195260257077024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74689253945108979759865103433372116844736721581973454558278441041 : Int) * 94476409044999478670892381582422733522740673827913051123195260257077024849 = (74689253945108979759865103433372116844736721581973454558278441041 : Int) * 94476409044999478670892381582422733522740673827913051123195260257077024849 := rfl
  have hBridge19 : (q11EdgeS003G014082F01LogP2 * (q11EdgeS003G014082F01LogY ^ 2)) = q11EdgeS003G014082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 2 q11EdgeS003G014082F01LogP2 q11EdgeS003G014082F01LogP3 q11EdgeS003G014082F01LogP2_exact hBridge19
theorem q11EdgeS003G014082F01LogP4_exact : (q11EdgeS003G014082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F01LogP4 := by
  have hBridge1 : q11EdgeS003G014082F01LogP4 = N3.frac (314541168030539399367766683703085356168341839219632422213309246528959831756018192963521) (430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201) := rfl
  have hBridge2 : q11EdgeS003G014082F01LogP3 = N3.frac (74689253945108979759865103433372116844736721581973454558278441041) (94476409044999478670892381582422733522740673827913051123195260257077024849) := rfl
  have hBridge3 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt4 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge8 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge10 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge9.trans hBridge8
  have hInt11 : (94476409044999478670892381582422733522740673827913051123195260257077024849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74689253945108979759865103433372116844736721581973454558278441041 : Int) * (4211330966857744391281 : Int) * (430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201 : Int) = (314541168030539399367766683703085356168341839219632422213309246528959831756018192963521 : Int) * 94476409044999478670892381582422733522740673827913051123195260257077024849 * 4554504399635269916302449 := rfl
  have hBridge15 : (q11EdgeS003G014082F01LogP3 * (q11EdgeS003G014082F01LogY ^ 2)) = N3.frac (314541168030539399367766683703085356168341839219632422213309246528959831756018192963521) (430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314541168030539399367766683703085356168341839219632422213309246528959831756018192963521 : Int) * 430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201 = (314541168030539399367766683703085356168341839219632422213309246528959831756018192963521 : Int) * 430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201 := rfl
  have hBridge19 : (q11EdgeS003G014082F01LogP3 * (q11EdgeS003G014082F01LogY ^ 2)) = q11EdgeS003G014082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 3 q11EdgeS003G014082F01LogP3 q11EdgeS003G014082F01LogP4 q11EdgeS003G014082F01LogP3_exact hBridge19
theorem q11EdgeS003G014082F01LogP5_exact : (q11EdgeS003G014082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F01LogP5 := by
  have hBridge1 : q11EdgeS003G014082F01LogP5 = N3.frac (1324636961278615728945686412070723300538212108147230744249063071297463077644860985914305293923142917583460401) (1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249) := rfl
  have hBridge2 : q11EdgeS003G014082F01LogP4 = N3.frac (314541168030539399367766683703085356168341839219632422213309246528959831756018192963521) (430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201) := rfl
  have hBridge3 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt4 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge8 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge10 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge9.trans hBridge8
  have hInt11 : (430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314541168030539399367766683703085356168341839219632422213309246528959831756018192963521 : Int) * (4211330966857744391281 : Int) * (1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249 : Int) = (1324636961278615728945686412070723300538212108147230744249063071297463077644860985914305293923142917583460401 : Int) * 430293220657191535025858779647283563124365532404158185613765820277721613590873554001846831772555201 * 4554504399635269916302449 := rfl
  have hBridge15 : (q11EdgeS003G014082F01LogP4 * (q11EdgeS003G014082F01LogY ^ 2)) = N3.frac (1324636961278615728945686412070723300538212108147230744249063071297463077644860985914305293923142917583460401) (1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1324636961278615728945686412070723300538212108147230744249063071297463077644860985914305293923142917583460401 : Int) * 1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249 = (1324636961278615728945686412070723300538212108147230744249063071297463077644860985914305293923142917583460401 : Int) * 1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249 := rfl
  have hBridge19 : (q11EdgeS003G014082F01LogP4 * (q11EdgeS003G014082F01LogY ^ 2)) = q11EdgeS003G014082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 4 q11EdgeS003G014082F01LogP4 q11EdgeS003G014082F01LogP5 q11EdgeS003G014082F01LogP4_exact hBridge19
theorem q11EdgeS003G014082F01LogP6_exact : (q11EdgeS003G014082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F01LogP6 := by
  have hBridge1 : q11EdgeS003G014082F01LogP6 = N3.frac (5578484654876977296943871535145703101006612605458105684786115904093833251672084191160267832137194702428914686407068959169313163681) (8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801) := rfl
  have hBridge2 : q11EdgeS003G014082F01LogP5 = N3.frac (1324636961278615728945686412070723300538212108147230744249063071297463077644860985914305293923142917583460401) (1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249) := rfl
  have hBridge3 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hInt4 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge8 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge10 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge9.trans hBridge8
  have hInt11 : (1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1324636961278615728945686412070723300538212108147230744249063071297463077644860985914305293923142917583460401 : Int) * (4211330966857744391281 : Int) * (8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801 : Int) = (5578484654876977296943871535145703101006612605458105684786115904093833251672084191160267832137194702428914686407068959169313163681 : Int) * 1959772366616408855533241676202659944001745302238453157976841022946401150969208952668610774758636446624151045067410663987249 * 4554504399635269916302449 := rfl
  have hBridge15 : (q11EdgeS003G014082F01LogP5 * (q11EdgeS003G014082F01LogY ^ 2)) = N3.frac (5578484654876977296943871535145703101006612605458105684786115904093833251672084191160267832137194702428914686407068959169313163681) (8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5578484654876977296943871535145703101006612605458105684786115904093833251672084191160267832137194702428914686407068959169313163681 : Int) * 8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801 = (5578484654876977296943871535145703101006612605458105684786115904093833251672084191160267832137194702428914686407068959169313163681 : Int) * 8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801 := rfl
  have hBridge19 : (q11EdgeS003G014082F01LogP5 * (q11EdgeS003G014082F01LogY ^ 2)) = q11EdgeS003G014082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01LogY ^ 2) 5 q11EdgeS003G014082F01LogP5 q11EdgeS003G014082F01LogP6 q11EdgeS003G014082F01LogP5_exact hBridge19
def q11EdgeS003G014082F01LogPositive : QI := ⟨((2981604823513 : Rat) / 1099511627776), ((2981604823515 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082F01LogPositive_exact : logPos q11EdgeS003G014082F01LogArgument q11EdgeS003G014082F01LogK = q11EdgeS003G014082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082F01LogArgument q11EdgeS003G014082F01LogK q11EdgeS003G014082F01LogDown q11EdgeS003G014082F01LogUp q11EdgeS003G014082F01LogY q11EdgeS003G014082F01LogH0 q11EdgeS003G014082F01LogP6 q11EdgeS003G014082F01LogPositive
    q11EdgeS003G014082F01LogDown_exact q11EdgeS003G014082F01LogUp_exact q11EdgeS003G014082F01LogY_exact q11EdgeS003G014082F01LogH0_exact q11EdgeS003G014082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F01LogDown = N3.frac (1034616859367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082F01LogUp = N3.frac (129327107421) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G014082F01LogY = N3.frac (-64894768409) (2134128487143) := rfl
  have hBridge7 : q11EdgeS003G014082F01LogH0 = N3.frac (251581681334728920619403895073517837360036027703478661648720708078031919681805104378175148618266901117180859916525536346131396) (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955) := rfl
  have hBridge8 : q11EdgeS003G014082F01LogP6 = N3.frac (5578484654876977296943871535145703101006612605458105684786115904093833251672084191160267832137194702428914686407068959169313163681) (8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1034616859367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034616859366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2134128487143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2134128487142 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-64894768409 : Int) * 1 < (0 : Int) * 2134128487143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64894768408 rfl
  have hBridge16 : q11EdgeS003G014082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082F01LogY) = N3.frac (64894768409) (2134128487143) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-64894768409) (2134128487143))
  have hInt18 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-64894768409 : Int) * (251581681334728920619403895073517837360036027703478661648720708078031919681805104378175148618266901117180859916525536346131396 : Int) * (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 : Int) = (-16326334946164071312390760602428476084410065969713555871367000461846376928260431219695748223621586894949555275250395753116709006503868964 : Int) * 2134128487143 * 251504120382439136460099348446008026146890647120601488607027931278121481041048482259138382760691677316766050783651035211696955 := rfl
  have hBridge22 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0) = N3.frac (-16326334946164071312390760602428476084410065969713555871367000461846376928260431219695748223621586894949555275250395753116709006503868964) (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16326334946164071312390760602428476084410065969713555871367000461846376928260431219695748223621586894949555275250395753116709006503868964 : Int) * (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 : Int) = (-32652669892328142624781521204856952168820131939427111742734000923692753856520862439391496447243173789899110550500791506233418013007737928 : Int) * 1 * 536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) = N3.frac (-32652669892328142624781521204856952168820131939427111742734000923692753856520862439391496447243173789899110550500791506233418013007737928) (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19048786691621098426737753477553700816739105942204824894648095353806196550118214985972473631209029544685336914531420149719825609033194643067138990875374758697543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64894768409 : Int) * (5578484654876977296943871535145703101006612605458105684786115904093833251672084191160267832137194702428914686407068959169313163681 : Int) * (19048786691621098426737753477553700816739105942204824894648095353806196550118214985972473631209029544685336914531420149719825609033194643067138990875374758697543 : Int) = (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529 : Int) * 2134128487143 * 8925791866038059305420963155382173147253179036050991194370764993687644429077377210706999334514730480634707190336406873285750496686628185213363472801 := rfl
  have hBridge32 : ((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) = N3.frac (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529) (19048786691621098426737753477553700816739105942204824894648095353806196550118214985972473631209029544685336914531420149719825609033194643067138990875374758697543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2134128487143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-64894768409 : Int) * (-64894768409 : Int) * (4554504399635269916302449 : Int) = (4211330966857744391281 : Int) * 2134128487143 * 2134128487143 := rfl
  have hBridge37 : (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) = N3.frac (4211330966857744391281) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082F01LogY ^ 2) = (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogY) := pow_two q11EdgeS003G014082F01LogY
  have hBridge39 : (q11EdgeS003G014082F01LogY ^ 2) = N3.frac (4211330966857744391281) (4554504399635269916302449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4554504399635269916302449 - (4211330966857744391281 : Int) * 1) * (4554504399635269916302449 : Int) = (4550293068668412171911168 : Int) * 1 * 4554504399635269916302449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2)) = N3.frac (4550293068668412171911168) (4554504399635269916302449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19048786691621098426737753477553700816739105942204824894648095353806196550118214985972473631209029544685336914531420149719825609033194643067138990875374758697543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4554504399635269916302449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19031173195566090600555995869566754171805239956273664623503108441626253053563702267063020491081212406917196263394606826920308529538789034738379948253052168830976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4550293068668412171911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529 : Int) * 4554504399635269916302449 * (19031173195566090600555995869566754171805239956273664623503108441626253053563702267063020491081212406917196263394606826920308529538789034738379948253052168830976 : Int) = (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529 : Int) * 19048786691621098426737753477553700816739105942204824894648095353806196550118214985972473631209029544685336914531420149719825609033194643067138990875374758697543 * (4550293068668412171911168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))) = N3.frac (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529) (19031173195566090600555995869566754171805239956273664623503108441626253053563702267063020491081212406917196263394606826920308529538789034738379948253052168830976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19031173195566090600555995869566754171805239956273664623503108441626253053563702267063020491081212406917196263394606826920308529538789034738379948253052168830976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529 : Int) * (9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488 : Int) = (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529 : Int) * 1 * 19031173195566090600555995869566754171805239956273664623503108441626253053563702267063020491081212406917196263394606826920308529538789034738379948253052168830976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2)))) = N3.frac (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529) (9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G014082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G014082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G014082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((129327107421 : Int) * 1099511627776 - (1034616859367 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G014082F01LogUp - q11EdgeS003G014082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1034616859367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1034616859367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1034616859367 : Int) = (1 : Int) * 1099511627776 * (1034616859367 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082F01LogUp - q11EdgeS003G014082F01LogDown) / q11EdgeS003G014082F01LogDown) = N3.frac (1) (1034616859367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32652669892328142624781521204856952168820131939427111742734000923692753856520862439391496447243173789899110550500791506233418013007737928 : Int) * 9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488 - (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529 : Int) * 536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565) * (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) = (-31838403746695391970258254178392017109714866390898860605933279719380773124378434057183276099666711354816107117575675442773899015031305426485856686216281752525503 : Int) * 536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 * 9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) = N3.frac (-31838403746695391970258254178392017109714866390898860605933279719380773124378434057183276099666711354816107117575675442773899015031305426485856686216281752525503) (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-31838403746695391970258254178392017109714866390898860605933279719380773124378434057183276099666711354816107117575675442773899015031305426485856686216281752525503 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840) * (49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 : Int) = (135346988774425034369974616083027156427363737409701475729443075474146802254611782050159606006066706512068381955375926398036453547890368414253484757653016446699881477091046881137 : Int) * 523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) + ((q11EdgeS003G014082F01LogK : Rat) * L2.lo)) = N3.frac (135346988774425034369974616083027156427363737409701475729443075474146802254611782050159606006066706512068381955375926398036453547890368414253484757653016446699881477091046881137) (49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32652669892328142624781521204856952168820131939427111742734000923692753856520862439391496447243173789899110550500791506233418013007737928 : Int) * 9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488 + (362014469751401734071123366745127706811297259808783857766041346294800963872323315595695665968955737729066088359605600405785254776673604953529 : Int) * 536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565) * (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) = (-31838403746695391930436662505737826361891296048934812856690581140414548770113885964755170073711146639289583860990544292576629295474689381849478660782185207637313 : Int) * 536742107942005784877867154882559116858499324232945523949110269416122366709103354126211271687758601120301061548175893374384645311929749565 * 9515586597783045300277997934783377085902619978136832311751554220813126526781851133531510245540606203458598131697303413460154264769394517369189974126526084415488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) = N3.frac (-31838403746695391930436662505737826361891296048934812856690581140414548770113885964755170073711146639289583860990544292576629295474689381849478660782185207637313) (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1034616859367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-31838403746695391930436662505737826361891296048934812856690581140414548770113885964755170073711146639289583860990544292576629295474689381849478660782185207637313 : Int) * 1034616859367 + (1 : Int) * 523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840) * (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) = (-31838403746189545482894459981791421618331288779772266346306613767005046406588767154025174798420233563734366910421349791963473033331004232064398415454208197993793 : Int) * 523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 * 1034616859367 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) + ((q11EdgeS003G014082F01LogUp - q11EdgeS003G014082F01LogDown) / q11EdgeS003G014082F01LogDown)) = N3.frac (-31838403746189545482894459981791421618331288779772266346306613767005046406588767154025174798420233563734366910421349791963473033331004232064398415454208197993793) (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-31838403746189545482894459981791421618331288779772266346306613767005046406588767154025174798420233563734366910421349791963473033331004232064398415454208197993793 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840) * (49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 : Int) = (135346988774473275650478577955901689647411186250489261947945620101104297927445702417566163960582019187588198588712304401688198158741056198961764578000930221986835574296002529423 : Int) * 523357262878067491515289886413085739724644098797525777146335482144721958973001812344233063504733341190222897243351687740308484562316698455305448576958934642851840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) + ((q11EdgeS003G014082F01LogUp - q11EdgeS003G014082F01LogDown) / q11EdgeS003G014082F01LogDown)) + ((q11EdgeS003G014082F01LogK : Rat) * L2.hi)) = N3.frac (135346988774473275650478577955901689647411186250489261947945620101104297927445702417566163960582019187588198588712304401688198158741056198961764578000930221986835574296002529423) (49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2981604823513 : Int) * 49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 ≤ (135346988774425034369974616083027156427363737409701475729443075474146802254611782050159606006066706512068381955375926398036453547890368414253484757653016446699881477091046881137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33780347589256658944307963640222122273787745664256921490117041576471598649732185588188284295421682669796685502073345324151304009036792248668310265457981230648209634870859661312 rfl
  have hInt115 : (135346988774425034369974616083027156427363737409701475729443075474146802254611782050159606006066706512068381955375926398036453547890368414253484757653016446699881477091046881137 : Int) * 1099511627776 < ((2981604823513 : Int)+1) * 49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16130890401892050497381516799258252989869261438473426824772435404188073035772900580504596669308898727281151225388630511678286269809633614149973633559251153351790365129140338687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) + ((q11EdgeS003G014082F01LogK : Rat) * L2.lo))) = N3.frac (2981604823513) 1099511627776 := root129_rdn_cert (2981604823513 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2981604823515 : Int)-1) * 49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 < (135346988774473275650478577955901689647411186250489261947945620101104297927445702417566163960582019187588198588712304401688198158741056198961764578000930221986835574296002529423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36910958451017681963938084191299017900793825846759025159346322197912053038971611565907812309090394737439973325782358786997111983950552961477548077893129761461526375696064053247 rfl
  have hInt119 : (135346988774473275650478577955901689647411186250489261947945620101104297927445702417566163960582019187588198588712304401688198158741056198961764578000930221986835574296002529423 : Int) * 1099511627776 ≤ (2981604823515 : Int) * 49911237991148709441689480439480375263657007102730348314889476980659671685505086168692880964730581397077836727461975835829590278846425862818283899017232384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13000279540131027477751396248181357362863181255971323155543154782747618646533474602785068655640186659637863401679617048832478294895872901340735821124102622538473624303935946752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) + ((q11EdgeS003G014082F01LogUp - q11EdgeS003G014082F01LogDown) / q11EdgeS003G014082F01LogDown)) + ((q11EdgeS003G014082F01LogK : Rat) * L2.hi))) = N3.frac (2981604823515) 1099511627776 := root129_rup_cert (2981604823515 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082F01LogPositive.lo = N3.frac (2981604823513) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G014082F01LogPositive.hi = N3.frac (2981604823515) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2981604823513 : Int) * 1099511627776 = (2981604823513 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) + ((q11EdgeS003G014082F01LogK : Rat) * L2.lo))) = q11EdgeS003G014082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2981604823515 : Int) * 1099511627776 = (2981604823515 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082F01LogY * q11EdgeS003G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F01LogY) * q11EdgeS003G014082F01LogP6) / ((1 : Rat) - (q11EdgeS003G014082F01LogY ^ 2))))) + ((q11EdgeS003G014082F01LogUp - q11EdgeS003G014082F01LogDown) / q11EdgeS003G014082F01LogDown)) + ((q11EdgeS003G014082F01LogK : Rat) * L2.hi))) = q11EdgeS003G014082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082F01LogValue : QI := ⟨((2981604823513 : Rat) / 1099511627776), ((2981604823515 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082F01LogValue_exact : logI q11EdgeS003G014082F01LogArgument = q11EdgeS003G014082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082F01LogArgument q11EdgeS003G014082F01LogK q11EdgeS003G014082F01LogPositive q11EdgeS003G014082F01LogValue q11EdgeS003G014082F01LogK_exact q11EdgeS003G014082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F01LogArgument = N3.frac (619307174558355931109788208268269260662521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (619307174558355931109788208268269260662521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619307174558355931109788208268269260662520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F01LogPositive.lo = N3.frac (2981604823513) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G014082F01LogPositive.hi = N3.frac (2981604823515) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082F01LogValue.lo = N3.frac (2981604823513) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G014082F01LogValue.hi = N3.frac (2981604823515) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2981604823513 : Int) * 1099511627776 = (2981604823513 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G014082F01LogPositive.lo = q11EdgeS003G014082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2981604823515 : Int) * 1099511627776 = (2981604823515 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082F01LogPositive.hi = q11EdgeS003G014082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082F01AtanMagnitude : Rat := ((785081660141392180789 : Rat) / 54350358490000000000)
def q11EdgeS003G014082F01AtanReduced : Rat := ((54350358490000000000 : Rat) / 785081660141392180789)
def q11EdgeS003G014082F01AtanRatio : Rat := ((54350358490000000000 : Rat) / 785081660141392180789)
def q11EdgeS003G014082F01AtanDown : Rat := ((76118006785 : Rat) / 1099511627776)
def q11EdgeS003G014082F01AtanUp : Rat := ((38059003393 : Rat) / 549755813888)
def q11EdgeS003G014082F01AtanIndex : Nat := 0
theorem q11EdgeS003G014082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082F01AtanArgument = q11EdgeS003G014082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082F01AtanArgument = N3.frac (785081660141392180789) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (785081660141392180789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 785081660141392180789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082F01AtanMagnitude = N3.frac (785081660141392180789) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (785081660141392180789 : Int) * 54350358490000000000 = (785081660141392180789 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082F01AtanArgument = q11EdgeS003G014082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082F01AtanMagnitude = q11EdgeS003G014082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G014082F01AtanMagnitude = N3.frac (785081660141392180789) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (785081660141392180789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730731301651392180788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (785081660141392180789 : Int) = (54350358490000000000 : Int) * 1 * (785081660141392180789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082F01AtanMagnitude) = N3.frac (54350358490000000000) (785081660141392180789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082F01AtanReduced = N3.frac (54350358490000000000) (785081660141392180789) := rfl
  have hInt14 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 785081660141392180789 = (54350358490000000000 : Int) * 785081660141392180789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082F01AtanMagnitude) = q11EdgeS003G014082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082F01AtanIndex_exact : atIdx q11EdgeS003G014082F01AtanReduced = q11EdgeS003G014082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G014082F01AtanReduced = N3.frac (54350358490000000000) (785081660141392180789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (785081660141392180789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785081660141392180788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54350358490000000000 : Int) * 8 < (1 : Int) * 785081660141392180789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350278792221392180788 rfl
  have hBridge13 : q11EdgeS003G014082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G014082F01AtanIndex]
theorem q11EdgeS003G014082F01AtanRatio_exact : (q11EdgeS003G014082F01AtanReduced - (q11EdgeS003G014082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082F01AtanReduced * ((q11EdgeS003G014082F01AtanIndex : Rat) / 4)) = q11EdgeS003G014082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G014082F01AtanReduced = N3.frac (54350358490000000000) (785081660141392180789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G014082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G014082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G014082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 1 - (0 : Int) * 785081660141392180789) * (785081660141392180789 : Int) = (54350358490000000000 : Int) * 785081660141392180789 * 1 := rfl
  have hBridge16 : (q11EdgeS003G014082F01AtanReduced - ((q11EdgeS003G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (54350358490000000000) (785081660141392180789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 785081660141392180789 * 1 := rfl
  have hBridge22 : (q11EdgeS003G014082F01AtanReduced * ((q11EdgeS003G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082F01AtanReduced * ((q11EdgeS003G014082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54350358490000000000 : Int) * 1 * (785081660141392180789 : Int) = (54350358490000000000 : Int) * 785081660141392180789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F01AtanReduced - ((q11EdgeS003G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F01AtanReduced * ((q11EdgeS003G014082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54350358490000000000) (785081660141392180789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082F01AtanRatio = N3.frac (54350358490000000000) (785081660141392180789) := rfl
  have hInt35 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (785081660141392180789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54350358490000000000 : Int) * 785081660141392180789 = (54350358490000000000 : Int) * 785081660141392180789 := rfl
  have hBridge38 : ((q11EdgeS003G014082F01AtanReduced - ((q11EdgeS003G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F01AtanReduced * ((q11EdgeS003G014082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082F01AtanDown_exact : rdn q11EdgeS003G014082F01AtanRatio = q11EdgeS003G014082F01AtanDown := by
  have hBridge1 : q11EdgeS003G014082F01AtanRatio = N3.frac (54350358490000000000) (785081660141392180789) := rfl
  have hInt2 : 0 < (785081660141392180789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76118006785 : Int) * 785081660141392180789 ≤ (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127487341596951346635 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 < ((76118006785 : Int)+1) * 785081660141392180789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657594318544440834153 rfl
  have hBridge5 : (rdn q11EdgeS003G014082F01AtanRatio) = N3.frac (76118006785) 1099511627776 := root129_rdn_cert (76118006785 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76118006785 : Int) * 1099511627776 = (76118006785 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082F01AtanRatio) = q11EdgeS003G014082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082F01AtanUp_exact : rup q11EdgeS003G014082F01AtanRatio = q11EdgeS003G014082F01AtanUp := by
  have hBridge1 : q11EdgeS003G014082F01AtanRatio = N3.frac (54350358490000000000) (785081660141392180789) := rfl
  have hInt2 : 0 < (785081660141392180789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76118006786 : Int)-1) * 785081660141392180789 < (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127487341596951346634 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 ≤ (76118006786 : Int) * 785081660141392180789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657594318544440834154 rfl
  have hBridge5 : (rup q11EdgeS003G014082F01AtanRatio) = N3.frac (76118006786) 1099511627776 := root129_rup_cert (76118006786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F01AtanUp = N3.frac (38059003393) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76118006786 : Int) * 549755813888 = (38059003393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082F01AtanRatio) = q11EdgeS003G014082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082F01AtanH0 : Rat := ((1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G014082F01AtanH1 : Rat := ((491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G014082F01AtanH2 : Rat := ((1220248984201938767584096218294859711777889700240165506823687731340392285893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G014082F01AtanH3 : Rat := ((144151433815399899860866795002343962232012877172799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G014082F01AtanH4 : Rat := ((13246038457148629167441911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F01AtanP1 : Rat := ((5793950956921306036225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082F01AtanP2 : Rat := ((33569867691209317915557623574584621012250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082F01AtanP3 : Rat := ((194502167033203862072138769348620975652908369265987970485028890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082F01AtanP4 : Rat := ((1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082F01AtanP5 : Rat := ((6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082F01AtanP6 : Rat := ((37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082F01AtanH6_exact : hsum (-q11EdgeS003G014082F01AtanDown ^ 2) 6 0 = q11EdgeS003G014082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge8 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (-5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082F01AtanH5_exact : hsum (-q11EdgeS003G014082F01AtanDown ^ 2) 5 1 = q11EdgeS003G014082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge8 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (-5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5793950956921306036225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH6)) = q11EdgeS003G014082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F01AtanDown ^ 2) 5 0 q11EdgeS003G014082F01AtanH6 q11EdgeS003G014082F01AtanH5 q11EdgeS003G014082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02a72e749f89c993 : q11EdgeS003G014082F01AtanH4 = N3.frac (13246038457148629167441911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanH4_exact : hsum (-q11EdgeS003G014082F01AtanDown ^ 2) 4 2 = q11EdgeS003G014082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge8 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (-5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F01AtanH4 = N3.frac (13246038457148629167441911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02a72e749f89c993
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5793950956921306036225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5793950956921306036225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH5) = N3.frac (-5793950956921306036225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5793950956921306036225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13246038457148629167441911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH5)) = N3.frac (13246038457148629167441911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13246038457148629167441911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13246038457148629167441911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH5)) = q11EdgeS003G014082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F01AtanDown ^ 2) 4 1 q11EdgeS003G014082F01AtanH5 q11EdgeS003G014082F01AtanH4 q11EdgeS003G014082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_69c22ce2de5ee603 : q11EdgeS003G014082F01AtanH3 = N3.frac (144151433815399899860866795002343962232012877172799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanH3_exact : hsum (-q11EdgeS003G014082F01AtanDown ^ 2) 3 3 = q11EdgeS003G014082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge8 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (-5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F01AtanH3 = N3.frac (144151433815399899860866795002343962232012877172799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69c22ce2de5ee603
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F01AtanH4 = N3.frac (13246038457148629167441911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02a72e749f89c993
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5793950956921306036225 : Int) * (13246038457148629167441911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-76746897194212720185429062366865244846349225975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH4) = N3.frac (-76746897194212720185429062366865244846349225975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-76746897194212720185429062366865244846349225975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144151433815399899860866795002343962232012877172799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH4)) = N3.frac (144151433815399899860866795002343962232012877172799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144151433815399899860866795002343962232012877172799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144151433815399899860866795002343962232012877172799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH4)) = q11EdgeS003G014082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F01AtanDown ^ 2) 3 2 q11EdgeS003G014082F01AtanH4 q11EdgeS003G014082F01AtanH3 q11EdgeS003G014082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69793fd77083d187 : q11EdgeS003G014082F01AtanH2 = N3.frac (1220248984201938767584096218294859711777889700240165506823687731340392285893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanH2_exact : hsum (-q11EdgeS003G014082F01AtanDown ^ 2) 2 4 = q11EdgeS003G014082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge8 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (-5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F01AtanH2 = N3.frac (1220248984201938767584096218294859711777889700240165506823687731340392285893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69793fd77083d187
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F01AtanH3 = N3.frac (144151433815399899860866795002343962232012877172799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69c22ce2de5ee603
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5793950956921306036225 : Int) * (144151433815399899860866795002343962232012877172799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-835206337896314563425789943996563938111328058927686230917073231078643775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH3) = N3.frac (-835206337896314563425789943996563938111328058927686230917073231078643775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-835206337896314563425789943996563938111328058927686230917073231078643775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220248984201938767584096218294859711777889700240165506823687731340392285893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH3)) = N3.frac (1220248984201938767584096218294859711777889700240165506823687731340392285893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220248984201938767584096218294859711777889700240165506823687731340392285893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220248984201938767584096218294859711777889700240165506823687731340392285893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH3)) = q11EdgeS003G014082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F01AtanDown ^ 2) 2 3 q11EdgeS003G014082F01AtanH3 q11EdgeS003G014082F01AtanH2 q11EdgeS003G014082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_144e52899c6b92ba : q11EdgeS003G014082F01AtanH1 = N3.frac (491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanH1_exact : hsum (-q11EdgeS003G014082F01AtanDown ^ 2) 1 5 = q11EdgeS003G014082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge8 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (-5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F01AtanH1 = N3.frac (491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_144e52899c6b92ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F01AtanH2 = N3.frac (1220248984201938767584096218294859711777889700240165506823687731340392285893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69793fd77083d187
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5793950956921306036225 : Int) * (1220248984201938767584096218294859711777889700240165506823687731340392285893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1414012553939814954868001389061710464633527603543918775036570073614967395992630437372129362894785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH2) = N3.frac (-1414012553939814954868001389061710464633527603543918775036570073614967395992630437372129362894785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1414012553939814954868001389061710464633527603543918775036570073614967395992630437372129362894785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH2)) = N3.frac (491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH2)) = q11EdgeS003G014082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F01AtanDown ^ 2) 1 4 q11EdgeS003G014082F01AtanH2 q11EdgeS003G014082F01AtanH1 q11EdgeS003G014082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_165776f7050b80af : q11EdgeS003G014082F01AtanH0 = N3.frac (1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanH0_exact : hsum (-q11EdgeS003G014082F01AtanDown ^ 2) 0 6 = q11EdgeS003G014082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge8 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (-5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F01AtanH0 = N3.frac (1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_165776f7050b80af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F01AtanH1 = N3.frac (491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_144e52899c6b92ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5793950956921306036225 : Int) * (491998992743790414078382012736104828008591217060842871082730041333317789259335336617932112719454271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2850618034812203174544551405002264312571830864341554597512242218287874808163461931972847688791524965284433395860156966975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH1) = N3.frac (-2850618034812203174544551405002264312571830864341554597512242218287874808163461931972847688791524965284433395860156966975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2850618034812203174544551405002264312571830864341554597512242218287874808163461931972847688791524965284433395860156966975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH1)) = N3.frac (1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F01AtanDown ^ 2)) * q11EdgeS003G014082F01AtanH1)) = q11EdgeS003G014082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F01AtanDown ^ 2) 0 5 q11EdgeS003G014082F01AtanH1 q11EdgeS003G014082F01AtanH0 q11EdgeS003G014082F01AtanH1_exact hBridge33
theorem q11EdgeS003G014082F01AtanP0_exact : (q11EdgeS003G014082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8b3e9c098e908172 : q11EdgeS003G014082F01AtanP1 = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanP1_exact : (q11EdgeS003G014082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G014082F01AtanP1 = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b3e9c098e908172
  have hBridge2 : q11EdgeS003G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge10 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5793950956921306036225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F01AtanP0 * (q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5793950956921306036225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5793950956921306036225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F01AtanP0 * (q11EdgeS003G014082F01AtanDown ^ 2)) = q11EdgeS003G014082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01AtanDown ^ 2) 0 q11EdgeS003G014082F01AtanP0 q11EdgeS003G014082F01AtanP1 q11EdgeS003G014082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0939a4cec176c7b1 : q11EdgeS003G014082F01AtanP2 = N3.frac (33569867691209317915557623574584621012250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanP2_exact : (q11EdgeS003G014082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G014082F01AtanP2 = N3.frac (33569867691209317915557623574584621012250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0939a4cec176c7b1
  have hBridge2 : q11EdgeS003G014082F01AtanP1 = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b3e9c098e908172
  have hBridge3 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge10 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5793950956921306036225 : Int) * (5793950956921306036225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33569867691209317915557623574584621012250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F01AtanP1 * (q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (33569867691209317915557623574584621012250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33569867691209317915557623574584621012250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33569867691209317915557623574584621012250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F01AtanP1 * (q11EdgeS003G014082F01AtanDown ^ 2)) = q11EdgeS003G014082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01AtanDown ^ 2) 1 q11EdgeS003G014082F01AtanP1 q11EdgeS003G014082F01AtanP2 q11EdgeS003G014082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8bcd33aa7b915c7 : q11EdgeS003G014082F01AtanP3 = N3.frac (194502167033203862072138769348620975652908369265987970485028890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanP3_exact : (q11EdgeS003G014082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G014082F01AtanP3 = N3.frac (194502167033203862072138769348620975652908369265987970485028890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8bcd33aa7b915c7
  have hBridge2 : q11EdgeS003G014082F01AtanP2 = N3.frac (33569867691209317915557623574584621012250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0939a4cec176c7b1
  have hBridge3 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge10 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33569867691209317915557623574584621012250625 : Int) * (5793950956921306036225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (194502167033203862072138769348620975652908369265987970485028890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F01AtanP2 * (q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (194502167033203862072138769348620975652908369265987970485028890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194502167033203862072138769348620975652908369265987970485028890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (194502167033203862072138769348620975652908369265987970485028890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F01AtanP2 * (q11EdgeS003G014082F01AtanDown ^ 2)) = q11EdgeS003G014082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01AtanDown ^ 2) 2 q11EdgeS003G014082F01AtanP2 q11EdgeS003G014082F01AtanP3 q11EdgeS003G014082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27d7dd147c971820 : q11EdgeS003G014082F01AtanP4 = N3.frac (1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanP4_exact : (q11EdgeS003G014082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G014082F01AtanP4 = N3.frac (1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27d7dd147c971820
  have hBridge2 : q11EdgeS003G014082F01AtanP3 = N3.frac (194502167033203862072138769348620975652908369265987970485028890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8bcd33aa7b915c7
  have hBridge3 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge10 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194502167033203862072138769348620975652908369265987970485028890625 : Int) * (5793950956921306036225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F01AtanP3 * (q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F01AtanP3 * (q11EdgeS003G014082F01AtanDown ^ 2)) = q11EdgeS003G014082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01AtanDown ^ 2) 3 q11EdgeS003G014082F01AtanP3 q11EdgeS003G014082F01AtanP4 q11EdgeS003G014082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_60ef074af799b68c : q11EdgeS003G014082F01AtanP5 = N3.frac (6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanP5_exact : (q11EdgeS003G014082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G014082F01AtanP5 = N3.frac (6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60ef074af799b68c
  have hBridge2 : q11EdgeS003G014082F01AtanP4 = N3.frac (1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27d7dd147c971820
  have hBridge3 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge10 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1126936016805299220942294481760149783762548686537745260957808914320432445426327812890625 : Int) * (5793950956921306036225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F01AtanP4 * (q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F01AtanP4 * (q11EdgeS003G014082F01AtanDown ^ 2)) = q11EdgeS003G014082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01AtanDown ^ 2) 4 q11EdgeS003G014082F01AtanP4 q11EdgeS003G014082F01AtanP5 q11EdgeS003G014082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_22a6957fd2a714a8 : q11EdgeS003G014082F01AtanP6 = N3.frac (37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanP6_exact : (q11EdgeS003G014082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G014082F01AtanP6 = N3.frac (37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22a6957fd2a714a8
  have hBridge2 : q11EdgeS003G014082F01AtanP5 = N3.frac (6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60ef074af799b68c
  have hBridge3 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76118006785 : Int) * (76118006785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5793950956921306036225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F01AtanDown ^ 2) = (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanDown) := pow_two q11EdgeS003G014082F01AtanDown
  have hBridge10 : (q11EdgeS003G014082F01AtanDown ^ 2) = N3.frac (5793950956921306036225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6529412012958148441766742546249170240781346397802478081808636540014008835324818114890639549739235178212890625 : Int) * (5793950956921306036225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F01AtanP5 * (q11EdgeS003G014082F01AtanDown ^ 2)) = N3.frac (37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F01AtanP5 * (q11EdgeS003G014082F01AtanDown ^ 2)) = q11EdgeS003G014082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F01AtanDown ^ 2) 5 q11EdgeS003G014082F01AtanP5 q11EdgeS003G014082F01AtanP6 q11EdgeS003G014082F01AtanP5_exact hBridge19
def q11EdgeS003G014082F01AtanSeries : QI := ⟨((2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Rat) / (9009 * 2 ^ 520)), ((2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G014082F01AtanShifted : QI := ⟨((2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Rat) / (9009 * 2 ^ 520)), ((2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G014082F01AtanPositive : QI := ⟨((4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G014082F01AtanValue : QI := ⟨((825556036537 : Rat) / 549755813888), ((412778018269 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ddb26ca5ef7618d1 : q11EdgeS003G014082F01AtanSeries.lo = N3.frac (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_177bc3238aeb5598 : q11EdgeS003G014082F01AtanSeries.hi = N3.frac (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanSeries_exact : atser q11EdgeS003G014082F01AtanRatio = q11EdgeS003G014082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082F01AtanRatio q11EdgeS003G014082F01AtanDown q11EdgeS003G014082F01AtanUp q11EdgeS003G014082F01AtanH0 q11EdgeS003G014082F01AtanP6 q11EdgeS003G014082F01AtanSeries
    q11EdgeS003G014082F01AtanDown_exact q11EdgeS003G014082F01AtanUp_exact q11EdgeS003G014082F01AtanH0_exact q11EdgeS003G014082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F01AtanDown = N3.frac (76118006785) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082F01AtanUp = N3.frac (38059003393) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082F01AtanH0 = N3.frac (1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_165776f7050b80af
  have hBridge7 : q11EdgeS003G014082F01AtanP6 = N3.frac (37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22a6957fd2a714a8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (76118006785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76118006785 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G014082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (76118006785 : Int) * (1786648547479415449457007434793084964597914283566310339794134691864380927249507485946371382134343992219796464781253855942593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (135996126259448539829602316487375486406345524233348824441865599978536831720202602203174189011431823781310454517538494547445706544493505 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanH0) = N3.frac (135996126259448539829602316487375486406345524233348824441865599978536831720202602203174189011431823781310454517538494547445706544493505) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76118006785 : Int) * (37831092980612335252702698382545531942096718924244315277942279022104254954474681573341975792462022984440881502644587240918212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2879627392182215608219918685070409325939952278201866691324089555442894843602073678110358988495930017384496967649681687047736958438668212890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanP6) = N3.frac (2879627392182215608219918685070409325939952278201866691324089555442894843602073678110358988495930017384496967649681687047736958438668212890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2879627392182215608219918685070409325939952278201866691324089555442894843602073678110358988495930017384496967649681687047736958438668212890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2879627392182215608219918685070409325939952278201866691324089555442894843602073678110358988495930017384496967649681687047736958438668212890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanP6) / (13 : Rat)) = N3.frac (2879627392182215608219918685070409325939952278201866691324089555442894843602073678110358988495930017384496967649681687047736958438668212890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((135996126259448539829602316487375486406345524233348824441865599978536831720202602203174189011431823781310454517538494547445706544493505 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2879627392182215608219918685070409325939952278201866691324089555442894843602073678110358988495930017384496967649681687047736958438668212890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanH0) - ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanP6) / (13 : Rat))) = N3.frac (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((135996126259448539829602316487375486406345524233348824441865599978536831720202602203174189011431823781310454517538494547445706544493505 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2879627392182215608219918685070409325939952278201866691324089555442894843602073678110358988495930017384496967649681687047736958438668212890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2137319969234041447104975054473555225959547426756275589786992608179939024188664451223081459652270385723460871846553866006279722381375430756415867383700033232565 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanH0) + ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanP6) / (13 : Rat))) = N3.frac (2137319969234041447104975054473555225959547426756275589786992608179939024188664451223081459652270385723460871846553866006279722381375430756415867383700033232565) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38059003393 : Int) * 1099511627776 - (76118006785 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G014082F01AtanUp - q11EdgeS003G014082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2137319969234041447104975054473555225959547426756275589786992608179939024188664451223081459652270385723460871846553866006279722381375430756415867383700033232565 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanH0) + ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F01AtanUp - q11EdgeS003G014082F01AtanDown)) = N3.frac (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G014082F01AtanSeries.lo = N3.frac (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddb26ca5ef7618d1
  have hBridge52 : q11EdgeS003G014082F01AtanSeries.hi = N3.frac (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_177bc3238aeb5598
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanH0) - ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanP6) / (13 : Rat))) = q11EdgeS003G014082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanH0) + ((q11EdgeS003G014082F01AtanDown * q11EdgeS003G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F01AtanUp - q11EdgeS003G014082F01AtanDown)) = q11EdgeS003G014082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f208541973489770 : q11EdgeS003G014082F01AtanShifted.lo = N3.frac (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81b3260f439813d1 : q11EdgeS003G014082F01AtanShifted.hi = N3.frac (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanShifted_exact : atanS q11EdgeS003G014082F01AtanReduced = q11EdgeS003G014082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082F01AtanReduced q11EdgeS003G014082F01AtanRatio q11EdgeS003G014082F01AtanIndex q11EdgeS003G014082F01AtanSeries q11EdgeS003G014082F01AtanShifted
    q11EdgeS003G014082F01AtanIndex_exact q11EdgeS003G014082F01AtanRatio_exact q11EdgeS003G014082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F01AtanSeries.lo = N3.frac (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddb26ca5ef7618d1
  have hBridge5 : q11EdgeS003G014082F01AtanSeries.hi = N3.frac (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_177bc3238aeb5598
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G014082F01AtanSeries.lo) = N3.frac (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G014082F01AtanSeries.hi) = N3.frac (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G014082F01AtanShifted.lo = N3.frac (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f208541973489770
  have hBridge17 : q11EdgeS003G014082F01AtanShifted.hi = N3.frac (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81b3260f439813d1
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G014082F01AtanSeries.lo) = q11EdgeS003G014082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G014082F01AtanSeries.hi) = q11EdgeS003G014082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G014082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5a40fe1fd1eceb58 : q11EdgeS003G014082F01AtanPositive.lo = N3.frac (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70f9816abad1f269 : q11EdgeS003G014082F01AtanPositive.hi = N3.frac (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F01AtanPositive_exact : atanP q11EdgeS003G014082F01AtanMagnitude = q11EdgeS003G014082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082F01AtanMagnitude q11EdgeS003G014082F01AtanReduced q11EdgeS003G014082F01AtanShifted q11EdgeS003G014082F01AtanPositive
    q11EdgeS003G014082F01AtanReduced_exact q11EdgeS003G014082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F01AtanMagnitude = N3.frac (785081660141392180789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (785081660141392180789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730731301651392180788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082F01AtanShifted.lo = N3.frac (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f208541973489770
  have hBridge24 : q11EdgeS003G014082F01AtanShifted.hi = N3.frac (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81b3260f439813d1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2137319969262165279794771828486072035402754062004764710454261333278029169237929425218108728123934223405959871014732746828752474647040521569310575546024401428149 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F01AtanShifted.hi) = N3.frac (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2137319969234037455941409489922722233152249919168949837013135020392704849000540607370828227178152524765902816487549771093482559922557182592991471389556966826315 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F01AtanShifted.lo) = N3.frac (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082F01AtanPositive.lo = N3.frac (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a40fe1fd1eceb58
  have hBridge46 : q11EdgeS003G014082F01AtanPositive.hi = N3.frac (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70f9816abad1f269
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F01AtanShifted.hi) = q11EdgeS003G014082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F01AtanShifted.lo) = q11EdgeS003G014082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082F01AtanValue_exact : atanI q11EdgeS003G014082F01AtanArgument = q11EdgeS003G014082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082F01AtanArgument q11EdgeS003G014082F01AtanMagnitude q11EdgeS003G014082F01AtanPositive q11EdgeS003G014082F01AtanValue
    q11EdgeS003G014082F01AtanMagnitude_exact q11EdgeS003G014082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F01AtanArgument = N3.frac (785081660141392180789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (785081660141392180789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 785081660141392180789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F01AtanPositive.lo = N3.frac (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a40fe1fd1eceb58
  have hBridge10 : q11EdgeS003G014082F01AtanPositive.hi = N3.frac (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70f9816abad1f269
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1651112073074 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2678238250562309202533613888726543507526785184100123488745335609481284974794064822766677266215093657628700110134188341116442194557947370904061613916310616000112748749737951232 rfl
  have hInt13 : (4428443879629347112454595496690664679464694959888286870410272326342401813592417336936315007429769509843733540342361151296601156712795978715695182234427631942009800566302249307 : Int) * 1099511627776 < ((1651112073074 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 270759348091325008161268709145440568705187635180073580100161584036521962386906483727660759961313397548533703596330526855761631864240779697682056588958222399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G014082F01AtanPositive.lo) = N3.frac (1651112073074) 1099511627776 := root129_rdn_cert (1651112073074 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1651112073076 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2678656770607287493994902000413079205412758264783013421416808636729382525380111277952511972840028219684988985687763076917178430845030623857096872275621701305878453218101428223 rfl
  have hInt17 : (4428443879632029590787875558780932000055303938501484726567296439943399921151666797262203345260680708180715066148214097191771947470718911016402063197866720068392885679082499749 : Int) * 1099511627776 ≤ (1651112073076 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 270340828046346716699980597458904870819214554497183647428688556788424411800860028541826053336378835492244828042755791055025395577157526744646798229647137094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G014082F01AtanPositive.hi) = N3.frac (1651112073076) 1099511627776 := root129_rup_cert (1651112073076 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082F01AtanValue.lo = N3.frac (825556036537) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G014082F01AtanValue.hi = N3.frac (412778018269) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651112073074 : Int) * 549755813888 = (825556036537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082F01AtanPositive.lo) = q11EdgeS003G014082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651112073076 : Int) * 274877906944 = (412778018269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082F01AtanPositive.hi) = q11EdgeS003G014082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082F01 : EV := ⟨⟨((15289907461 : Rat) / 8589934592), ((1957108155013 : Rat) / 1099511627776)⟩, ⟨((2981604823513 : Rat) / 2199023255552), ((2981604823515 : Rat) / 2199023255552)⟩, ⟨((825556036537 : Rat) / 549755813888), ((412778018269 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G014082F01AtU_exact : edge q11EdgeS003G014082F01U q11EdgeS003G014082Y = q11EdgeS003G014082F01 := by
  refine q11Edge082_exact q11EdgeS003G014082F01U q11EdgeS003G014082Y q11EdgeS003G014082F01LogArgument q11EdgeS003G014082F01AtanArgument q11EdgeS003G014082F01LogValue q11EdgeS003G014082F01AtanValue q11EdgeS003G014082F01
    q11EdgeS003G014082F01LogArgument_exact q11EdgeS003G014082F01AtanArgument_exact q11EdgeS003G014082F01LogValue_exact q11EdgeS003G014082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F01U = N3.frac (785081660141392180789) (202816461802779805000) := rfl
  have hBridge5 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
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
  have hInt17 : 0 < (202816461802779805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202816461802779804999 rfl
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (785081660141392180789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 785081660141392180789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082F01LogValue.lo = N3.frac (2981604823513) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G014082F01LogValue.hi = N3.frac (2981604823515) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2981604823513 : Int) * (2199023255552 : Int) = (2981604823513 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.lo) = N3.frac (2981604823513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2981604823515 : Int) * (2199023255552 : Int) = (2981604823515 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.hi) = N3.frac (2981604823515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082F01AtanValue.lo = N3.frac (825556036537) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G014082F01AtanValue.hi = N3.frac (412778018269) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2981604823513 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (782581567961 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.lo) - (1 : Rat)) = N3.frac (782581567961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (785081660141392180789 : Int) * (782581567961 : Int) * (445998116113086701754499727360000 : Int) = (614390436570875609799280802101229 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.lo) - (1 : Rat))) = N3.frac (614390436570875609799280802101229) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (825556036537 : Int) * (174218014106674492872851456 : Int) = (70108228967764825233015625 : Int) * 40563292360555961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082F01AtanValue.lo) = N3.frac (70108228967764825233015625) (174218014106674492872851456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((614390436570875609799280802101229 : Int) * 174218014106674492872851456 + (70108228967764825233015625 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (793867502728353562395800802101229 : Int) * 445998116113086701754499727360000 * 174218014106674492872851456 := rfl
  have hBridge57 : ((q11EdgeS003G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F01AtanValue.lo)) = N3.frac (793867502728353562395800802101229) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2981604823515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (782581567963 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.hi) - (1 : Rat)) = N3.frac (782581567963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (785081660141392180789 : Int) * (782581567963 : Int) * (445998116113086701754499727360000 : Int) = (614390436572445773119563586462807 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.hi) - (1 : Rat))) = N3.frac (614390436572445773119563586462807) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (412778018269 : Int) * (87109007053337246436425728 : Int) = (35054114483924873834078125 : Int) * 40563292360555961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082F01AtanValue.hi) = N3.frac (35054114483924873834078125) (87109007053337246436425728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((614390436572445773119563586462807 : Int) * 87109007053337246436425728 + (35054114483924873834078125 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (793867502730141127150043586462807 : Int) * 445998116113086701754499727360000 * 87109007053337246436425728 := rfl
  have hBridge77 : ((q11EdgeS003G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F01AtanValue.hi)) = N3.frac (793867502730141127150043586462807) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1957108155008 : Int) * 445998116113086701754499727360000 ≤ (793867502728353562395800802101229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193275383566404329800120301256704 rfl
  have hInt80 : (793867502728353562395800802101229 : Int) * 1099511627776 < ((1957108155008 : Int)+1) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252722732546682371954379426103295 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F01AtanValue.lo))) = N3.frac (1957108155008) 1099511627776 := root129_rdn_cert (1957108155008 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1957108155013 : Int)-1) * 445998116113086701754499727360000 < (793867502730141127150043586462807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374731151806546758483305123807231 rfl
  have hInt84 : (793867502730141127150043586462807 : Int) * 1099511627776 ≤ (1957108155013 : Int) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71266964306539943271194603552768 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F01AtanValue.hi))) = N3.frac (1957108155013) 1099511627776 := root129_rup_cert (1957108155013 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082F01.g.lo = N3.frac (15289907461) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1957108155008 : Int) * 8589934592 = (15289907461 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F01AtanValue.lo))) = q11EdgeS003G014082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082F01.g.hi = N3.frac (1957108155013) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1957108155013 : Int) * 1099511627776 = (1957108155013 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F01AtanValue.hi))) = q11EdgeS003G014082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082F01.l.lo = N3.frac (2981604823513) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2981604823513 : Int) * 2199023255552 = (2981604823513 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.lo) = q11EdgeS003G014082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082F01.l.hi = N3.frac (2981604823515) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2981604823515 : Int) * 2199023255552 = (2981604823515 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F01LogValue.hi) = q11EdgeS003G014082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082F01.a.lo = N3.frac (825556036537) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (825556036537 : Int) * 549755813888 = (825556036537 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G014082F01AtanValue.lo = q11EdgeS003G014082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082F01.a.hi = N3.frac (412778018269) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (412778018269 : Int) * 274877906944 = (412778018269 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G014082F01AtanValue.hi = q11EdgeS003G014082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082F01_exact : edge (q11EdgeS003G014082X + frequencyEdge 1) q11EdgeS003G014082Y = q11EdgeS003G014082F01 := by
  rw [q11EdgeS003G014082F01U_exact]
  exact q11EdgeS003G014082F01AtU_exact

end Li2Lean.P0.Q11Data
end
