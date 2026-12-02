/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082P00U : Rat := ((10779561052551019317831 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082P00LogArgument : Rat := ((116358732641561890875407435725046940594544561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082P00AtanArgument : Rat := ((10779561052551019317831 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082P00U_exact : q11EdgeS001G005082X - pinnedEdge 0 = q11EdgeS001G005082P00U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (8 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (10779561052551019317831 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 0) = N3.frac (10779561052551019317831) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P00U = N3.frac (10779561052551019317831) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10779561052551019317831 : Int) * 5006094321461720845000 = (10779561052551019317831 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 0) = q11EdgeS001G005082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P00LogArgument_exact : q11EdgeS001G005082P00U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P00LogArgument := by
  have hBridge1 : q11EdgeS001G005082P00U = N3.frac (10779561052551019317831) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10779561052551019317831 : Int) * (10779561052551019317831 : Int) * (25060980355371287241296828628707514025000000 : Int) = (116198936485674839459084935725046940594544561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082P00U * q11EdgeS001G005082P00U) = N3.frac (116198936485674839459084935725046940594544561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00U ^ 2) = (q11EdgeS001G005082P00U * q11EdgeS001G005082P00U) := pow_two q11EdgeS001G005082P00U
  have hBridge8 : (q11EdgeS001G005082P00U ^ 2) = N3.frac (116198936485674839459084935725046940594544561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116198936485674839459084935725046940594544561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (116358732641561890875407435725046940594544561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P00U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (116358732641561890875407435725046940594544561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P00LogArgument = N3.frac (116358732641561890875407435725046940594544561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116358732641561890875407435725046940594544561 : Int) * 25060980355371287241296828628707514025000000 = (116358732641561890875407435725046940594544561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082P00U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P00AtanArgument_exact : q11EdgeS001G005082P00U / q11EdgeS001G005082Y = q11EdgeS001G005082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P00U = N3.frac (10779561052551019317831) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10779561052551019317831 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (10779561052551019317831 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P00U / q11EdgeS001G005082Y) = N3.frac (10779561052551019317831) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P00AtanArgument = N3.frac (10779561052551019317831) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10779561052551019317831 : Int) * 399745113650000000000 = (10779561052551019317831 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P00U / q11EdgeS001G005082Y) = q11EdgeS001G005082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P00LogK : Int := 2
def q11EdgeS001G005082P00LogDown : Rat := ((638132356149 : Rat) / 549755813888)
def q11EdgeS001G005082P00LogUp : Rat := ((1276264712299 : Rat) / 1099511627776)
def q11EdgeS001G005082P00LogY : Rat := ((88376542261 : Rat) / 1187888170037)
theorem q11EdgeS001G005082P00LogK_exact : logRed q11EdgeS001G005082P00LogArgument = q11EdgeS001G005082P00LogK := by
  have hBridge1 : q11EdgeS001G005082P00LogArgument = N3.frac (116358732641561890875407435725046940594544561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5760505441162203312460876078301780134593041 : Int) * 116358732641561890875407435725046940594544561 + (-26746164874782881861550995034551657324658979 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P00LogArgument.num = (116358732641561890875407435725046940594544561 : Int) ∧ q11EdgeS001G005082P00LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (5760505441162203312460876078301780134593041) (-26746164874782881861550995034551657324658979) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116358732641561890875407435725046940594544561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116358732641561890875407435725046940594544561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116358732641561890875407435725046940594544561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116358732641561890875407435725046940594544561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (116358732641561890875407435725046940594544561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P00LogArgument / pow2z (2 : Int)) = N3.frac (116358732641561890875407435725046940594544561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100243921421485148965187314514830056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100243921421485148965187314514830056099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116358732641561890875407435725046940594544561 : Int) * 3 ≤ (4 : Int) * 100243921421485148965187314514830056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51899487761254923234526950884179402616366317 rfl
  have hBridge42 : (q11EdgeS001G005082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100243921421485148965187314514830056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100243921421485148965187314514830056099999999 rfl
  have hInt45 : (2 : Int) * 100243921421485148965187314514830056100000000 ≤ (116358732641561890875407435725046940594544561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148588355081715374695847678145480709583633683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G005082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116358732641561890875407435725046940594544561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G005082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G005082P00LogDown_exact : rdn (q11EdgeS001G005082P00LogArgument / pow2z q11EdgeS001G005082P00LogK) = q11EdgeS001G005082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogArgument = N3.frac (116358732641561890875407435725046940594544561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116358732641561890875407435725046940594544561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (116358732641561890875407435725046940594544561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P00LogArgument / pow2z q11EdgeS001G005082P00LogK) = N3.frac (116358732641561890875407435725046940594544561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100243921421485148965187314514830056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276264712298 : Int) * 100243921421485148965187314514830056100000000 ≤ (116358732641561890875407435725046940594544561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61036147533250884311635424286763572677326336 rfl
  have hInt18 : (116358732641561890875407435725046940594544561 : Int) * 1099511627776 < ((1276264712298 : Int)+1) * 100243921421485148965187314514830056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39207773888234264653551890228066483422673663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P00LogArgument / pow2z q11EdgeS001G005082P00LogK)) = N3.frac (1276264712298) 1099511627776 := root129_rdn_cert (1276264712298 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P00LogDown = N3.frac (638132356149) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276264712298 : Int) * 549755813888 = (638132356149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P00LogArgument / pow2z q11EdgeS001G005082P00LogK)) = q11EdgeS001G005082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P00LogUp_exact : rup (q11EdgeS001G005082P00LogArgument / pow2z q11EdgeS001G005082P00LogK) = q11EdgeS001G005082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogArgument = N3.frac (116358732641561890875407435725046940594544561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116358732641561890875407435725046940594544561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (116358732641561890875407435725046940594544561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P00LogArgument / pow2z q11EdgeS001G005082P00LogK) = N3.frac (116358732641561890875407435725046940594544561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100243921421485148965187314514830056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276264712299 : Int)-1) * 100243921421485148965187314514830056100000000 < (116358732641561890875407435725046940594544561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61036147533250884311635424286763572677326335 rfl
  have hInt18 : (116358732641561890875407435725046940594544561 : Int) * 1099511627776 ≤ (1276264712299 : Int) * 100243921421485148965187314514830056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39207773888234264653551890228066483422673664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P00LogArgument / pow2z q11EdgeS001G005082P00LogK)) = N3.frac (1276264712299) 1099511627776 := root129_rup_cert (1276264712299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P00LogUp = N3.frac (1276264712299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276264712299 : Int) * 1099511627776 = (1276264712299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P00LogArgument / pow2z q11EdgeS001G005082P00LogK)) = q11EdgeS001G005082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P00LogY_exact : logCoordinate q11EdgeS001G005082P00LogDown = q11EdgeS001G005082P00LogY := by
  have hBridge1 : q11EdgeS001G005082P00LogDown = N3.frac (638132356149) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638132356149 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88376542261 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P00LogDown - (1 : Rat)) = N3.frac (88376542261) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638132356149 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1187888170037 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P00LogDown + (1 : Rat)) = N3.frac (1187888170037) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88376542261 : Int) * 549755813888 * (1187888170037 : Int) = (88376542261 : Int) * 549755813888 * (1187888170037 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P00LogDown - (1 : Rat)) / (q11EdgeS001G005082P00LogDown + (1 : Rat))) = N3.frac (88376542261) (1187888170037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P00LogDown = ((q11EdgeS001G005082P00LogDown - (1 : Rat)) / (q11EdgeS001G005082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P00LogDown = N3.frac (88376542261) (1187888170037) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt23 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88376542261 : Int) * 1187888170037 = (88376542261 : Int) * 1187888170037 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P00LogDown = q11EdgeS001G005082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P00LogH0 : Rat := ((2774367468222057209250238799154686074052819079991596994224116361780734560197741657615685147064976576434379094910379180678676 : Rat) / 2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255)
def q11EdgeS001G005082P00LogH1 : Rat := ((656347794679213979099678241541643789745540225520187548922975512250708543892047893938879477711915301 : Rat) / 1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895)
def q11EdgeS001G005082P00LogH2 : Rat := ((279260546912662428888889038306251303435089273780023999629187421172146976416 : Rat) / 1390780339373007846127615337578212279111705659281601001809915228479943872455)
def q11EdgeS001G005082P00LogH3 : Rat := ((197975524384253970632757277532039427108820922767295 : Rat) / 1379861393158494474411297305840080750623113826513573)
def q11EdgeS001G005082P00LogH4 : Rat := ((15592155068650471741324148 : Rat) / 139696752146871409833555531)
def q11EdgeS001G005082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P00LogP1 : Rat := ((7810413222010318992121 : Rat) / 1411078304513852624581369)
def q11EdgeS001G005082P00LogP2 : Rat := ((61002554698553612468999250929322393260078641 : Rat) / 1991141981469688996264498276825513348662501914161)
def q11EdgeS001G005082P00LogP3 : Rat := ((476455159793990843985031060823639098446296482130110917000319387561 : Rat) / 2809657251258601709348717853693358139619607392488082831939222683797866409)
def q11EdgeS001G005082P00LogP4 : Rat := ((3721311679750025421047549755039864700419693104588519907206569754678759112256725504406881 : Rat) / 3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921)
def q11EdgeS001G005082P00LogP5 : Rat := ((29064981946741028389289025485035559766737651817144941591195892463077792777340878156209556735189816355817184601 : Rat) / 5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849)
def q11EdgeS001G005082P00LogP6 : Rat := ((227009519294317349261285795741393209917070841702498968521269277270707495140013359779429554556310841768401721420880308882414121528721 : Rat) / 7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281)
theorem q11EdgeS001G005082P00LogH6_exact : hsum (q11EdgeS001G005082P00LogY ^ 2) 6 0 = q11EdgeS001G005082P00LogH6 := by
  have hBridge1 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt2 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge6 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge8 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P00LogH5_exact : hsum (q11EdgeS001G005082P00LogY ^ 2) 5 1 = q11EdgeS001G005082P00LogH5 := by
  have hBridge1 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt2 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge6 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge8 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7810413222010318992121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1411078304513852624581369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH6)) = q11EdgeS001G005082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 5 0 q11EdgeS001G005082P00LogH6 q11EdgeS001G005082P00LogH5 q11EdgeS001G005082P00LogH6_exact hBridge32
theorem q11EdgeS001G005082P00LogH4_exact : hsum (q11EdgeS001G005082P00LogY ^ 2) 4 2 = q11EdgeS001G005082P00LogH4 := by
  have hBridge1 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt2 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge6 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge8 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogH4 = N3.frac (15592155068650471741324148) (139696752146871409833555531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15521861349652378870395059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7810413222010318992121 : Int) * (1 : Int) * (15521861349652378870395059 : Int) = (7810413222010318992121 : Int) * 1411078304513852624581369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH5) = N3.frac (7810413222010318992121) (15521861349652378870395059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15521861349652378870395059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139696752146871409833555531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15521861349652378870395059 + (7810413222010318992121 : Int) * 9) * (139696752146871409833555531 : Int) = (15592155068650471741324148 : Int) * 9 * 15521861349652378870395059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH5)) = N3.frac (15592155068650471741324148) (139696752146871409833555531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139696752146871409833555531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139696752146871409833555531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15592155068650471741324148 : Int) * 139696752146871409833555531 = (15592155068650471741324148 : Int) * 139696752146871409833555531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH5)) = q11EdgeS001G005082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 4 1 q11EdgeS001G005082P00LogH5 q11EdgeS001G005082P00LogH4 q11EdgeS001G005082P00LogH5_exact hBridge32
theorem q11EdgeS001G005082P00LogH3_exact : hsum (q11EdgeS001G005082P00LogY ^ 2) 3 3 = q11EdgeS001G005082P00LogH3 := by
  have hBridge1 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt2 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge6 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge8 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogH3 = N3.frac (197975524384253970632757277532039427108820922767295) (1379861393158494474411297305840080750623113826513573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P00LogH4 = N3.frac (15592155068650471741324148) (139696752146871409833555531) := rfl
  have hInt19 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139696752146871409833555531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197123056165499210630185329405725821517587689501939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7810413222010318992121 : Int) * (15592155068650471741324148 : Int) * (197123056165499210630185329405725821517587689501939 : Int) = (121781174107822857510278303759086513033319037908 : Int) * 1411078304513852624581369 * 139696752146871409833555531 := rfl
  have hBridge23 : ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH4) = N3.frac (121781174107822857510278303759086513033319037908) (197123056165499210630185329405725821517587689501939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197123056165499210630185329405725821517587689501939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1379861393158494474411297305840080750623113826513573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197123056165499210630185329405725821517587689501939 + (121781174107822857510278303759086513033319037908 : Int) * 7) * (1379861393158494474411297305840080750623113826513573 : Int) = (197975524384253970632757277532039427108820922767295 : Int) * 7 * 197123056165499210630185329405725821517587689501939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH4)) = N3.frac (197975524384253970632757277532039427108820922767295) (1379861393158494474411297305840080750623113826513573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1379861393158494474411297305840080750623113826513573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1379861393158494474411297305840080750623113826513573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197975524384253970632757277532039427108820922767295 : Int) * 1379861393158494474411297305840080750623113826513573 = (197975524384253970632757277532039427108820922767295 : Int) * 1379861393158494474411297305840080750623113826513573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH4)) = q11EdgeS001G005082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 3 2 q11EdgeS001G005082P00LogH4 q11EdgeS001G005082P00LogH3 q11EdgeS001G005082P00LogH4_exact hBridge32
theorem q11EdgeS001G005082P00LogH2_exact : hsum (q11EdgeS001G005082P00LogY ^ 2) 2 4 = q11EdgeS001G005082P00LogH2 := by
  have hBridge1 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt2 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge6 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge8 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogH2 = N3.frac (279260546912662428888889038306251303435089273780023999629187421172146976416) (1390780339373007846127615337578212279111705659281601001809915228479943872455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P00LogH3 = N3.frac (197975524384253970632757277532039427108820922767295) (1379861393158494474411297305840080750623113826513573) := rfl
  have hInt19 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1379861393158494474411297305840080750623113826513573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278156067874601569225523067515642455822341131856320200361983045695988774491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7810413222010318992121 : Int) * (197975524384253970632757277532039427108820922767295 : Int) * (278156067874601569225523067515642455822341131856320200361983045695988774491 : Int) = (220895807612171932673194158121769522549628384740759853440875095231640385 : Int) * 1411078304513852624581369 * 1379861393158494474411297305840080750623113826513573 := rfl
  have hBridge23 : ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH3) = N3.frac (220895807612171932673194158121769522549628384740759853440875095231640385) (278156067874601569225523067515642455822341131856320200361983045695988774491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278156067874601569225523067515642455822341131856320200361983045695988774491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1390780339373007846127615337578212279111705659281601001809915228479943872455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278156067874601569225523067515642455822341131856320200361983045695988774491 + (220895807612171932673194158121769522549628384740759853440875095231640385 : Int) * 5) * (1390780339373007846127615337578212279111705659281601001809915228479943872455 : Int) = (279260546912662428888889038306251303435089273780023999629187421172146976416 : Int) * 5 * 278156067874601569225523067515642455822341131856320200361983045695988774491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH3)) = N3.frac (279260546912662428888889038306251303435089273780023999629187421172146976416) (1390780339373007846127615337578212279111705659281601001809915228479943872455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1390780339373007846127615337578212279111705659281601001809915228479943872455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1390780339373007846127615337578212279111705659281601001809915228479943872455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (279260546912662428888889038306251303435089273780023999629187421172146976416 : Int) * 1390780339373007846127615337578212279111705659281601001809915228479943872455 = (279260546912662428888889038306251303435089273780023999629187421172146976416 : Int) * 1390780339373007846127615337578212279111705659281601001809915228479943872455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH3)) = q11EdgeS001G005082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 2 3 q11EdgeS001G005082P00LogH3 q11EdgeS001G005082P00LogH2 q11EdgeS001G005082P00LogH3_exact hBridge32
theorem q11EdgeS001G005082P00LogH1_exact : hsum (q11EdgeS001G005082P00LogY ^ 2) 1 5 = q11EdgeS001G005082P00LogH1 := by
  have hBridge1 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt2 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge6 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge8 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogH1 = N3.frac (656347794679213979099678241541643789745540225520187548922975512250708543892047893938879477711915301) (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P00LogH2 = N3.frac (279260546912662428888889038306251303435089273780023999629187421172146976416) (1390780339373007846127615337578212279111705659281601001809915228479943872455) := rfl
  have hInt19 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1390780339373007846127615337578212279111705659281601001809915228479943872455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7810413222010318992121 : Int) * (279260546912662428888889038306251303435089273780023999629187421172146976416 : Int) * (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 : Int) = (2181140267992491601199711628156846834374880757067070032632196210978383974647556265586290676818336 : Int) * 1411078304513852624581369 * 1390780339373007846127615337578212279111705659281601001809915228479943872455 := rfl
  have hBridge23 : ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH2) = N3.frac (2181140267992491601199711628156846834374880757067070032632196210978383974647556265586290676818336) (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 + (2181140267992491601199711628156846834374880757067070032632196210978383974647556265586290676818336 : Int) * 3) * (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 : Int) = (656347794679213979099678241541643789745540225520187548922975512250708543892047893938879477711915301 : Int) * 3 * 1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH2)) = N3.frac (656347794679213979099678241541643789745540225520187548922975512250708543892047893938879477711915301) (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (656347794679213979099678241541643789745540225520187548922975512250708543892047893938879477711915301 : Int) * 1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 = (656347794679213979099678241541643789745540225520187548922975512250708543892047893938879477711915301 : Int) * 1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH2)) = q11EdgeS001G005082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 1 4 q11EdgeS001G005082P00LogH2 q11EdgeS001G005082P00LogH1 q11EdgeS001G005082P00LogH2_exact hBridge32
theorem q11EdgeS001G005082P00LogH0_exact : hsum (q11EdgeS001G005082P00LogY ^ 2) 0 6 = q11EdgeS001G005082P00LogH0 := by
  have hBridge1 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt2 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge6 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge8 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P00LogH0 = N3.frac (2774367468222057209250238799154686074052819079991596994224116361780734560197741657615685147064976576434379094910379180678676) (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P00LogH1 = N3.frac (656347794679213979099678241541643789745540225520187548922975512250708543892047893938879477711915301) (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895) := rfl
  have hInt19 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7810413222010318992121 : Int) * (656347794679213979099678241541643789745540225520187548922975512250708543892047893938879477711915301 : Int) * (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 : Int) = (5126347493799846958649289128455366957490858750095507470209811178908935476429609211918567357477707514860587671098838343421 : Int) * 1411078304513852624581369 * 1962499963233664462495435589740460828733496034289361436671029948119190479752201013019879561105290895 := rfl
  have hBridge23 : ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH1) = N3.frac (5126347493799846958649289128455366957490858750095507470209811178908935476429609211918567357477707514860587671098838343421) (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 + (5126347493799846958649289128455366957490858750095507470209811178908935476429609211918567357477707514860587671098838343421 : Int) * 1) * (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 : Int) = (2774367468222057209250238799154686074052819079991596994224116361780734560197741657615685147064976576434379094910379180678676 : Int) * 1 * 2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH1)) = N3.frac (2774367468222057209250238799154686074052819079991596994224116361780734560197741657615685147064976576434379094910379180678676) (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2774367468222057209250238799154686074052819079991596994224116361780734560197741657615685147064976576434379094910379180678676 : Int) * 2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 = (2774367468222057209250238799154686074052819079991596994224116361780734560197741657615685147064976576434379094910379180678676 : Int) * 2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P00LogY ^ 2) * q11EdgeS001G005082P00LogH1)) = q11EdgeS001G005082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 0 5 q11EdgeS001G005082P00LogH1 q11EdgeS001G005082P00LogH0 q11EdgeS001G005082P00LogH1_exact hBridge32
theorem q11EdgeS001G005082P00LogP0_exact : (q11EdgeS001G005082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P00LogP0 := by
  have hBridge1 : q11EdgeS001G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P00LogP1_exact : (q11EdgeS001G005082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P00LogP1 := by
  have hBridge1 : q11EdgeS001G005082P00LogP1 = N3.frac (7810413222010318992121) (1411078304513852624581369) := rfl
  have hBridge2 : q11EdgeS001G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt4 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge8 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge10 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7810413222010318992121 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1 * 1411078304513852624581369 := rfl
  have hBridge15 : (q11EdgeS001G005082P00LogP0 * (q11EdgeS001G005082P00LogY ^ 2)) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7810413222010318992121 : Int) * 1411078304513852624581369 = (7810413222010318992121 : Int) * 1411078304513852624581369 := rfl
  have hBridge19 : (q11EdgeS001G005082P00LogP0 * (q11EdgeS001G005082P00LogY ^ 2)) = q11EdgeS001G005082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 0 q11EdgeS001G005082P00LogP0 q11EdgeS001G005082P00LogP1 q11EdgeS001G005082P00LogP0_exact hBridge19
theorem q11EdgeS001G005082P00LogP2_exact : (q11EdgeS001G005082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P00LogP2 := by
  have hBridge1 : q11EdgeS001G005082P00LogP2 = N3.frac (61002554698553612468999250929322393260078641) (1991141981469688996264498276825513348662501914161) := rfl
  have hBridge2 : q11EdgeS001G005082P00LogP1 = N3.frac (7810413222010318992121) (1411078304513852624581369) := rfl
  have hBridge3 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt4 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge8 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge10 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge9.trans hBridge8
  have hInt11 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1991141981469688996264498276825513348662501914161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7810413222010318992121 : Int) * (7810413222010318992121 : Int) * (1991141981469688996264498276825513348662501914161 : Int) = (61002554698553612468999250929322393260078641 : Int) * 1411078304513852624581369 * 1411078304513852624581369 := rfl
  have hBridge15 : (q11EdgeS001G005082P00LogP1 * (q11EdgeS001G005082P00LogY ^ 2)) = N3.frac (61002554698553612468999250929322393260078641) (1991141981469688996264498276825513348662501914161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1991141981469688996264498276825513348662501914161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1991141981469688996264498276825513348662501914161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61002554698553612468999250929322393260078641 : Int) * 1991141981469688996264498276825513348662501914161 = (61002554698553612468999250929322393260078641 : Int) * 1991141981469688996264498276825513348662501914161 := rfl
  have hBridge19 : (q11EdgeS001G005082P00LogP1 * (q11EdgeS001G005082P00LogY ^ 2)) = q11EdgeS001G005082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 1 q11EdgeS001G005082P00LogP1 q11EdgeS001G005082P00LogP2 q11EdgeS001G005082P00LogP1_exact hBridge19
theorem q11EdgeS001G005082P00LogP3_exact : (q11EdgeS001G005082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P00LogP3 := by
  have hBridge1 : q11EdgeS001G005082P00LogP3 = N3.frac (476455159793990843985031060823639098446296482130110917000319387561) (2809657251258601709348717853693358139619607392488082831939222683797866409) := rfl
  have hBridge2 : q11EdgeS001G005082P00LogP2 = N3.frac (61002554698553612468999250929322393260078641) (1991141981469688996264498276825513348662501914161) := rfl
  have hBridge3 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt4 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge8 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge10 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge9.trans hBridge8
  have hInt11 : (1991141981469688996264498276825513348662501914161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2809657251258601709348717853693358139619607392488082831939222683797866409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61002554698553612468999250929322393260078641 : Int) * (7810413222010318992121 : Int) * (2809657251258601709348717853693358139619607392488082831939222683797866409 : Int) = (476455159793990843985031060823639098446296482130110917000319387561 : Int) * 1991141981469688996264498276825513348662501914161 * 1411078304513852624581369 := rfl
  have hBridge15 : (q11EdgeS001G005082P00LogP2 * (q11EdgeS001G005082P00LogY ^ 2)) = N3.frac (476455159793990843985031060823639098446296482130110917000319387561) (2809657251258601709348717853693358139619607392488082831939222683797866409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2809657251258601709348717853693358139619607392488082831939222683797866409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2809657251258601709348717853693358139619607392488082831939222683797866409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (476455159793990843985031060823639098446296482130110917000319387561 : Int) * 2809657251258601709348717853693358139619607392488082831939222683797866409 = (476455159793990843985031060823639098446296482130110917000319387561 : Int) * 2809657251258601709348717853693358139619607392488082831939222683797866409 := rfl
  have hBridge19 : (q11EdgeS001G005082P00LogP2 * (q11EdgeS001G005082P00LogY ^ 2)) = q11EdgeS001G005082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 2 q11EdgeS001G005082P00LogP2 q11EdgeS001G005082P00LogP3 q11EdgeS001G005082P00LogP2_exact hBridge19
theorem q11EdgeS001G005082P00LogP4_exact : (q11EdgeS001G005082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P00LogP4 := by
  have hBridge1 : q11EdgeS001G005082P00LogP4 = N3.frac (3721311679750025421047549755039864700419693104588519907206569754678759112256725504406881) (3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921) := rfl
  have hBridge2 : q11EdgeS001G005082P00LogP3 = N3.frac (476455159793990843985031060823639098446296482130110917000319387561) (2809657251258601709348717853693358139619607392488082831939222683797866409) := rfl
  have hBridge3 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt4 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge8 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge10 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge9.trans hBridge8
  have hInt11 : (2809657251258601709348717853693358139619607392488082831939222683797866409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (476455159793990843985031060823639098446296482130110917000319387561 : Int) * (7810413222010318992121 : Int) * (3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921 : Int) = (3721311679750025421047549755039864700419693104588519907206569754678759112256725504406881 : Int) * 2809657251258601709348717853693358139619607392488082831939222683797866409 * 1411078304513852624581369 := rfl
  have hBridge15 : (q11EdgeS001G005082P00LogP3 * (q11EdgeS001G005082P00LogY ^ 2)) = N3.frac (3721311679750025421047549755039864700419693104588519907206569754678759112256725504406881) (3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3721311679750025421047549755039864700419693104588519907206569754678759112256725504406881 : Int) * 3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921 = (3721311679750025421047549755039864700419693104588519907206569754678759112256725504406881 : Int) * 3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921 := rfl
  have hBridge19 : (q11EdgeS001G005082P00LogP3 * (q11EdgeS001G005082P00LogY ^ 2)) = q11EdgeS001G005082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 3 q11EdgeS001G005082P00LogP3 q11EdgeS001G005082P00LogP4 q11EdgeS001G005082P00LogP3_exact hBridge19
theorem q11EdgeS001G005082P00LogP5_exact : (q11EdgeS001G005082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P00LogP5 := by
  have hBridge1 : q11EdgeS001G005082P00LogP5 = N3.frac (29064981946741028389289025485035559766737651817144941591195892463077792777340878156209556735189816355817184601) (5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849) := rfl
  have hBridge2 : q11EdgeS001G005082P00LogP4 = N3.frac (3721311679750025421047549755039864700419693104588519907206569754678759112256725504406881) (3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921) := rfl
  have hBridge3 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt4 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge8 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge10 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge9.trans hBridge8
  have hInt11 : (3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3721311679750025421047549755039864700419693104588519907206569754678759112256725504406881 : Int) * (7810413222010318992121 : Int) * (5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849 : Int) = (29064981946741028389289025485035559766737651817144941591195892463077792777340878156209556735189816355817184601 : Int) * 3964646390371039318172597150990829957037365725837093811456626157816546423741820228322989012333921 * 1411078304513852624581369 := rfl
  have hBridge15 : (q11EdgeS001G005082P00LogP4 * (q11EdgeS001G005082P00LogY ^ 2)) = N3.frac (29064981946741028389289025485035559766737651817144941591195892463077792777340878156209556735189816355817184601) (5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29064981946741028389289025485035559766737651817144941591195892463077792777340878156209556735189816355817184601 : Int) * 5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849 = (29064981946741028389289025485035559766737651817144941591195892463077792777340878156209556735189816355817184601 : Int) * 5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849 := rfl
  have hBridge19 : (q11EdgeS001G005082P00LogP4 * (q11EdgeS001G005082P00LogY ^ 2)) = q11EdgeS001G005082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 4 q11EdgeS001G005082P00LogP4 q11EdgeS001G005082P00LogP5 q11EdgeS001G005082P00LogP4_exact hBridge19
theorem q11EdgeS001G005082P00LogP6_exact : (q11EdgeS001G005082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P00LogP6 := by
  have hBridge1 : q11EdgeS001G005082P00LogP6 = N3.frac (227009519294317349261285795741393209917070841702498968521269277270707495140013359779429554556310841768401721420880308882414121528721) (7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281) := rfl
  have hBridge2 : q11EdgeS001G005082P00LogP5 = N3.frac (29064981946741028389289025485035559766737651817144941591195892463077792777340878156209556735189816355817184601) (5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849) := rfl
  have hBridge3 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hInt4 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge8 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge10 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge9.trans hBridge8
  have hInt11 : (5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29064981946741028389289025485035559766737651817144941591195892463077792777340878156209556735189816355817184601 : Int) * (7810413222010318992121 : Int) * (7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281 : Int) = (227009519294317349261285795741393209917070841702498968521269277270707495140013359779429554556310841768401721420880308882414121528721 : Int) * 5594426506521732045033514161669152943626925699477780781321023334549142676204670804856094100419189634180845469170263317849 * 1411078304513852624581369 := rfl
  have hBridge15 : (q11EdgeS001G005082P00LogP5 * (q11EdgeS001G005082P00LogY ^ 2)) = N3.frac (227009519294317349261285795741393209917070841702498968521269277270707495140013359779429554556310841768401721420880308882414121528721) (7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227009519294317349261285795741393209917070841702498968521269277270707495140013359779429554556310841768401721420880308882414121528721 : Int) * 7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281 = (227009519294317349261285795741393209917070841702498968521269277270707495140013359779429554556310841768401721420880308882414121528721 : Int) * 7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281 := rfl
  have hBridge19 : (q11EdgeS001G005082P00LogP5 * (q11EdgeS001G005082P00LogY ^ 2)) = q11EdgeS001G005082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00LogY ^ 2) 5 q11EdgeS001G005082P00LogP5 q11EdgeS001G005082P00LogP6 q11EdgeS001G005082P00LogP5_exact hBridge19
def q11EdgeS001G005082P00LogPositive : QI := ⟨((844076315037 : Rat) / 549755813888), ((1688152630075 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P00LogPositive_exact : logPos q11EdgeS001G005082P00LogArgument q11EdgeS001G005082P00LogK = q11EdgeS001G005082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P00LogArgument q11EdgeS001G005082P00LogK q11EdgeS001G005082P00LogDown q11EdgeS001G005082P00LogUp q11EdgeS001G005082P00LogY q11EdgeS001G005082P00LogH0 q11EdgeS001G005082P00LogP6 q11EdgeS001G005082P00LogPositive
    q11EdgeS001G005082P00LogDown_exact q11EdgeS001G005082P00LogUp_exact q11EdgeS001G005082P00LogY_exact q11EdgeS001G005082P00LogH0_exact q11EdgeS001G005082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P00LogDown = N3.frac (638132356149) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082P00LogUp = N3.frac (1276264712299) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P00LogY = N3.frac (88376542261) (1187888170037) := rfl
  have hBridge7 : q11EdgeS001G005082P00LogH0 = N3.frac (2774367468222057209250238799154686074052819079991596994224116361780734560197741657615685147064976576434379094910379180678676) (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255) := rfl
  have hBridge8 : q11EdgeS001G005082P00LogP6 = N3.frac (227009519294317349261285795741393209917070841702498968521269277270707495140013359779429554556310841768401721420880308882414121528721) (7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638132356149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638132356148 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1187888170037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187888170036 rfl
  have hInt15 : (0 : Int) * 1187888170037 ≤ (88376542261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88376542261 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G005082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88376542261 : Int) * (2774367468222057209250238799154686074052819079991596994224116361780734560197741657615685147064976576434379094910379180678676 : Int) * (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 : Int) = (245189003802870213485663449357836004899717140969064511284928192552296653074938964121032790896057902520228000774642055668783564175526436 : Int) * 1187888170037 * 2769241120728257362291589510026230707095328221241501486753906550601825624721312048403766579707498868919518507239280342335255 := rfl
  have hBridge21 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0) = N3.frac (245189003802870213485663449357836004899717140969064511284928192552296653074938964121032790896057902520228000774642055668783564175526436) (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (245189003802870213485663449357836004899717140969064511284928192552296653074938964121032790896057902520228000774642055668783564175526436 : Int) * (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 : Int) = (490378007605740426971326898715672009799434281938129022569856385104593306149877928242065581792115805040456001549284111337567128351052872 : Int) * 1 * 3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) = N3.frac (490378007605740426971326898715672009799434281938129022569856385104593306149877928242065581792115805040456001549284111337567128351052872) (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9377395751853701759993385220220274523193248163708615056293360474090014054382099406525247057869495750218032838317463818370635731860630812939985350953516315397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88376542261 : Int) * (227009519294317349261285795741393209917070841702498968521269277270707495140013359779429554556310841768401721420880308882414121528721 : Int) * (9377395751853701759993385220220274523193248163708615056293360474090014054382099406525247057869495750218032838317463818370635731860630812939985350953516315397 : Int) = (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181 : Int) * 1187888170037 * 7894173869550041336652114054443480402013633479348574216003399737618304814072036872296305209937844955093990518466890843089514706309701500610555281 := rfl
  have hBridge31 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) = N3.frac (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181) (9377395751853701759993385220220274523193248163708615056293360474090014054382099406525247057869495750218032838317463818370635731860630812939985350953516315397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1187888170037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88376542261 : Int) * (88376542261 : Int) * (1411078304513852624581369 : Int) = (7810413222010318992121 : Int) * 1187888170037 * 1187888170037 := rfl
  have hBridge36 : (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) = N3.frac (7810413222010318992121) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G005082P00LogY ^ 2) = (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogY) := pow_two q11EdgeS001G005082P00LogY
  have hBridge38 : (q11EdgeS001G005082P00LogY ^ 2) = N3.frac (7810413222010318992121) (1411078304513852624581369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1411078304513852624581369 - (7810413222010318992121 : Int) * 1) * (1411078304513852624581369 : Int) = (1403267891291842305589248 : Int) * 1 * 1411078304513852624581369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2)) = N3.frac (1403267891291842305589248) (1411078304513852624581369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9377395751853701759993385220220274523193248163708615056293360474090014054382099406525247057869495750218032838317463818370635731860630812939985350953516315397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1411078304513852624581369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9325491236325391095118384048028223413461323598005942088627616048621444636942140292564832849674020286068189282338938026396576315779154263862323088215112679424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1403267891291842305589248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181 : Int) * 1411078304513852624581369 * (9325491236325391095118384048028223413461323598005942088627616048621444636942140292564832849674020286068189282338938026396576315779154263862323088215112679424 : Int) = (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181 : Int) * 9377395751853701759993385220220274523193248163708615056293360474090014054382099406525247057869495750218032838317463818370635731860630812939985350953516315397 * (1403267891291842305589248 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))) = N3.frac (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181) (9325491236325391095118384048028223413461323598005942088627616048621444636942140292564832849674020286068189282338938026396576315779154263862323088215112679424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9325491236325391095118384048028223413461323598005942088627616048621444636942140292564832849674020286068189282338938026396576315779154263862323088215112679424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181 : Int) * (4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712 : Int) = (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181 : Int) * 1 * 9325491236325391095118384048028223413461323598005942088627616048621444636942140292564832849674020286068189282338938026396576315779154263862323088215112679424 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2)))) = N3.frac (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181) (4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G005082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G005082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G005082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G005082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276264712299 : Int) * 549755813888 - (638132356149 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G005082P00LogUp - q11EdgeS001G005082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276264712298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638132356149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1276264712298 : Int) = (1 : Int) * 1099511627776 * (638132356149 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G005082P00LogUp - q11EdgeS001G005082P00LogDown) / q11EdgeS001G005082P00LogDown) = N3.frac (1) (1276264712298) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((490378007605740426971326898715672009799434281938129022569856385104593306149877928242065581792115805040456001549284111337567128351052872 : Int) * 4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712 - (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181 : Int) * 3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435) * (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) = (114688618778130419184367114066697036969103536053057445507273780262066833966410161197425059703288001356485929875670819907643629270640524579555958374763867053511 : Int) * 3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 * 4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) = N3.frac (114688618778130419184367114066697036969103536053057445507273780262066833966410161197425059703288001356485929875670819907643629270640524579555958374763867053511) (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G005082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((114688618778130419184367114066697036969103536053057445507273780262066833966410161197425059703288001356485929875670819907643629270640524579555958374763867053511 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480) * (73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 : Int) = (112651670628964928883181948880172672251841598271572988010990657040370515779318003442596487707636894068440338236935746839922213786487935094073577958824182400109762208573590807 : Int) * 769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) + ((q11EdgeS001G005082P00LogK : Rat) * L2.lo)) = N3.frac (112651670628964928883181948880172672251841598271572988010990657040370515779318003442596487707636894068440338236935746839922213786487935094073577958824182400109762208573590807) (73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((490378007605740426971326898715672009799434281938129022569856385104593306149877928242065581792115805040456001549284111337567128351052872 : Int) * 4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712 + (20062316375563532114135521258538250843254455547051741280828862960075607681610842802651353666718210211797638707577577585769405290986201381778181 : Int) * 3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435) * (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) = (114688618778137039748771050032294701691118853675835719477604307336689507491186986147959991281412876303195946885040713128417129871243828483301983821219853853241 : Int) * 3289548767293100626848528791861044658520245992442449473338312847755309582381573677291990249266839330127054174995622662741452961099754435 * 4662745618162695547559192024014111706730661799002971044313808024310722318471070146282416424837010143034094641169469013198288157889577131931161544107556339712 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) = N3.frac (114688618778137039748771050032294701691118853675835719477604307336689507491186986147959991281412876303195946885040713128417129871243828483301983821219853853241) (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276264712298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((114688618778137039748771050032294701691118853675835719477604307336689507491186986147959991281412876303195946885040713128417129871243828483301983821219853853241 : Int) * 1276264712298 + (1 : Int) * 769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480) * (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) = (114688618778739855935400211915548100334607176994651290434038030372427981203183815232405187088857508024298963968781822257224658843174750218617004855543308051001 : Int) * 769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 * 1276264712298 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) + ((q11EdgeS001G005082P00LogUp - q11EdgeS001G005082P00LogDown) / q11EdgeS001G005082P00LogDown)) = N3.frac (114688618778739855935400211915548100334607176994651290434038030372427981203183815232405187088857508024298963968781822257224658843174750218617004855543308051001) (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G005082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((114688618778739855935400211915548100334607176994651290434038030372427981203183815232405187088857508024298963968781822257224658843174750218617004855543308051001 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480) * (73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 : Int) = (112651670629023049301022124881039061802641747646488921790705753371397749635652423711895295400228080574338454493011340377899649928848636694474167098083807019691679333279429353 : Int) * 769353026996844765347266683962328431610559196835490222311778324011269182547726574136598710098106673600625615792962387177717546051780226768641654777746796052480 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) + ((q11EdgeS001G005082P00LogUp - q11EdgeS001G005082P00LogDown) / q11EdgeS001G005082P00LogDown)) + ((q11EdgeS001G005082P00LogK : Rat) * L2.hi)) = N3.frac (112651670629023049301022124881039061802641747646488921790705753371397749635652423711895295400228080574338454493011340377899649928848636694474167098083807019691679333279429353) (73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688152630074 : Int) * 73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 ≤ (112651670628964928883181948880172672251841598271572988010990657040370515779318003442596487707636894068440338236935746839922213786487935094073577958824182400109762208573590807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9094049203677238069235107399330118298269706194169971387211938358438899748657403202098835186744009582040210882051941179805829180096890566990453486905215017037651289919455232 rfl
  have hInt114 : (112651670628964928883181948880172672251841598271572988010990657040370515779318003442596487707636894068440338236935746839922213786487935094073577958824182400109762208573590807 : Int) * 1099511627776 < ((1688152630074 : Int)+1) * 73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64277173005952275227585216922638764416055168381968546213017165112484446060108635133376963429484730499806561864316694682326962916210885575954040262498432982962348710080544767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) + ((q11EdgeS001G005082P00LogK : Rat) * L2.lo))) = N3.frac (1688152630074) 1099511627776 := root129_rdn_cert (1688152630074 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688152630075 : Int)-1) * 73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 < (112651670629023049301022124881039061802641747646488921790705753371397749635652423711895295400228080574338454493011340377899649928848636694474167098083807019691679333279429353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72998124430150422992169068687719800776036959487739747835611169923315058662677727419024925597987639111802911528969628825914913169956948743727066438143677377083776173424508927 rfl
  have hInt118 : (112651670629023049301022124881039061802641747646488921790705753371397749635652423711895295400228080574338454493011340377899649928848636694474167098083807019691679333279429353 : Int) * 1099511627776 ≤ (1688152630075 : Int) * 73371222209629513296820324321968882714324874576138517600229103470923345808766038335475798616228740081846772746368635862132792096307776142944493749403648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373097779479090304651255634249081938287915088398769764617933547608287146088310916450873018241100970043861217399007036217878926350827399217427311259970622916223826575491072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) + ((q11EdgeS001G005082P00LogUp - q11EdgeS001G005082P00LogDown) / q11EdgeS001G005082P00LogDown)) + ((q11EdgeS001G005082P00LogK : Rat) * L2.hi))) = N3.frac (1688152630075) 1099511627776 := root129_rup_cert (1688152630075 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G005082P00LogPositive.lo = N3.frac (844076315037) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G005082P00LogPositive.hi = N3.frac (1688152630075) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688152630074 : Int) * 549755813888 = (844076315037 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) + ((q11EdgeS001G005082P00LogK : Rat) * L2.lo))) = q11EdgeS001G005082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688152630075 : Int) * 1099511627776 = (1688152630075 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P00LogY * q11EdgeS001G005082P00LogP6) / ((1 : Rat) - (q11EdgeS001G005082P00LogY ^ 2))))) + ((q11EdgeS001G005082P00LogUp - q11EdgeS001G005082P00LogDown) / q11EdgeS001G005082P00LogDown)) + ((q11EdgeS001G005082P00LogK : Rat) * L2.hi))) = q11EdgeS001G005082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G005082P00LogValue : QI := ⟨((844076315037 : Rat) / 549755813888), ((1688152630075 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P00LogValue_exact : logI q11EdgeS001G005082P00LogArgument = q11EdgeS001G005082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P00LogArgument q11EdgeS001G005082P00LogK q11EdgeS001G005082P00LogPositive q11EdgeS001G005082P00LogValue q11EdgeS001G005082P00LogK_exact q11EdgeS001G005082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P00LogArgument = N3.frac (116358732641561890875407435725046940594544561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (116358732641561890875407435725046940594544561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116358732641561890875407435725046940594544560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P00LogPositive.lo = N3.frac (844076315037) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G005082P00LogPositive.hi = N3.frac (1688152630075) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082P00LogValue.lo = N3.frac (844076315037) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G005082P00LogValue.hi = N3.frac (1688152630075) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844076315037 : Int) * 549755813888 = (844076315037 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G005082P00LogPositive.lo = q11EdgeS001G005082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1688152630075 : Int) * 1099511627776 = (1688152630075 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082P00LogPositive.hi = q11EdgeS001G005082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P00AtanMagnitude : Rat := ((10779561052551019317831 : Rat) / 399745113650000000000)
def q11EdgeS001G005082P00AtanReduced : Rat := ((399745113650000000000 : Rat) / 10779561052551019317831)
def q11EdgeS001G005082P00AtanRatio : Rat := ((399745113650000000000 : Rat) / 10779561052551019317831)
def q11EdgeS001G005082P00AtanDown : Rat := ((20386934053 : Rat) / 549755813888)
def q11EdgeS001G005082P00AtanUp : Rat := ((40773868107 : Rat) / 1099511627776)
def q11EdgeS001G005082P00AtanIndex : Nat := 0
theorem q11EdgeS001G005082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P00AtanArgument = q11EdgeS001G005082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P00AtanArgument = N3.frac (10779561052551019317831) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (10779561052551019317831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779561052551019317831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P00AtanMagnitude = N3.frac (10779561052551019317831) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10779561052551019317831 : Int) * 399745113650000000000 = (10779561052551019317831 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082P00AtanArgument = q11EdgeS001G005082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P00AtanMagnitude = q11EdgeS001G005082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P00AtanMagnitude = N3.frac (10779561052551019317831) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (10779561052551019317831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10379815938901019317830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (10779561052551019317831 : Int) = (399745113650000000000 : Int) * 1 * (10779561052551019317831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P00AtanMagnitude) = N3.frac (399745113650000000000) (10779561052551019317831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P00AtanReduced = N3.frac (399745113650000000000) (10779561052551019317831) := rfl
  have hInt14 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 10779561052551019317831 = (399745113650000000000 : Int) * 10779561052551019317831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P00AtanMagnitude) = q11EdgeS001G005082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P00AtanIndex_exact : atIdx q11EdgeS001G005082P00AtanReduced = q11EdgeS001G005082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P00AtanReduced = N3.frac (399745113650000000000) (10779561052551019317831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10779561052551019317831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10779561052551019317830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 10779561052551019317831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7581600143351019317830 rfl
  have hBridge13 : q11EdgeS001G005082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P00AtanIndex]
theorem q11EdgeS001G005082P00AtanRatio_exact : (q11EdgeS001G005082P00AtanReduced - (q11EdgeS001G005082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P00AtanReduced * ((q11EdgeS001G005082P00AtanIndex : Rat) / 4)) = q11EdgeS001G005082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P00AtanReduced = N3.frac (399745113650000000000) (10779561052551019317831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 10779561052551019317831) * (10779561052551019317831 : Int) = (399745113650000000000 : Int) * 10779561052551019317831 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P00AtanReduced - ((q11EdgeS001G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (10779561052551019317831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10779561052551019317831 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P00AtanReduced * ((q11EdgeS001G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P00AtanReduced * ((q11EdgeS001G005082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (10779561052551019317831 : Int) = (399745113650000000000 : Int) * 10779561052551019317831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P00AtanReduced - ((q11EdgeS001G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P00AtanReduced * ((q11EdgeS001G005082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (10779561052551019317831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P00AtanRatio = N3.frac (399745113650000000000) (10779561052551019317831) := rfl
  have hInt35 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10779561052551019317831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 10779561052551019317831 = (399745113650000000000 : Int) * 10779561052551019317831 := rfl
  have hBridge38 : ((q11EdgeS001G005082P00AtanReduced - ((q11EdgeS001G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P00AtanReduced * ((q11EdgeS001G005082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P00AtanDown_exact : rdn q11EdgeS001G005082P00AtanRatio = q11EdgeS001G005082P00AtanDown := by
  have hBridge1 : q11EdgeS001G005082P00AtanRatio = N3.frac (399745113650000000000) (10779561052551019317831) := rfl
  have hInt2 : 0 < (10779561052551019317831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40773868106 : Int) * 10779561052551019317831 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7523820241300712001914 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((40773868106 : Int)+1) * 10779561052551019317831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3255740811250307315916 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P00AtanRatio) = N3.frac (40773868106) 1099511627776 := root129_rdn_cert (40773868106 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40773868106 : Int) * 549755813888 = (20386934053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P00AtanRatio) = q11EdgeS001G005082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P00AtanUp_exact : rup q11EdgeS001G005082P00AtanRatio = q11EdgeS001G005082P00AtanUp := by
  have hBridge1 : q11EdgeS001G005082P00AtanRatio = N3.frac (399745113650000000000) (10779561052551019317831) := rfl
  have hInt2 : 0 < (10779561052551019317831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40773868107 : Int)-1) * 10779561052551019317831 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7523820241300712001913 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (40773868107 : Int) * 10779561052551019317831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3255740811250307315917 rfl
  have hBridge5 : (rup q11EdgeS001G005082P00AtanRatio) = N3.frac (40773868107) 1099511627776 := root129_rup_cert (40773868107 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P00AtanUp = N3.frac (40773868107) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40773868107 : Int) * 1099511627776 = (40773868107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P00AtanRatio) = q11EdgeS001G005082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P00AtanH0 : Rat := ((8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G005082P00AtanH1 : Rat := ((9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G005082P00AtanH2 : Rat := ((19112868286821625467134596103423131170534524284863147846294199561126782637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G005082P00AtanH3 : Rat := ((9033379864537255638982630379913761801837513162575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G005082P00AtanH4 : Rat := ((3320805360219497891380703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G005082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P00AtanP1 : Rat := ((415627080081371006809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G005082P00AtanP2 : Rat := ((172745869696966387919990816189110324362481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G005082P00AtanP3 : Rat := ((71797861418267130008671535277578359963972403220831640035133129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G005082P00AtanP4 : Rat := ((29841135497361290175821977919453382949131067584916301136583864729474774839080475361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G005082P00AtanP5 : Rat := ((12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G005082P00AtanP6 : Rat := ((5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G005082P00AtanH6_exact : hsum (-q11EdgeS001G005082P00AtanDown ^ 2) 6 0 = q11EdgeS001G005082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge8 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (-415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P00AtanH5_exact : hsum (-q11EdgeS001G005082P00AtanDown ^ 2) 5 1 = q11EdgeS001G005082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge8 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (-415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-415627080081371006809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH6)) = q11EdgeS001G005082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P00AtanDown ^ 2) 5 0 q11EdgeS001G005082P00AtanH6 q11EdgeS001G005082P00AtanH5 q11EdgeS001G005082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad813bace1340d01 : q11EdgeS001G005082P00AtanH4 = N3.frac (3320805360219497891380703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanH4_exact : hsum (-q11EdgeS001G005082P00AtanDown ^ 2) 4 2 = q11EdgeS001G005082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge8 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (-415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P00AtanH4 = N3.frac (3320805360219497891380703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ad813bace1340d01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-415627080081371006809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-415627080081371006809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH5) = N3.frac (-415627080081371006809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-415627080081371006809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320805360219497891380703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH5)) = N3.frac (3320805360219497891380703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320805360219497891380703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320805360219497891380703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH5)) = q11EdgeS001G005082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P00AtanDown ^ 2) 4 1 q11EdgeS001G005082P00AtanH5 q11EdgeS001G005082P00AtanH4 q11EdgeS001G005082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_287a83d26a96287d : q11EdgeS001G005082P00AtanH3 = N3.frac (9033379864537255638982630379913761801837513162575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanH3_exact : hsum (-q11EdgeS001G005082P00AtanDown ^ 2) 3 3 = q11EdgeS001G005082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge8 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (-415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P00AtanH3 = N3.frac (9033379864537255638982630379913761801837513162575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_287a83d26a96287d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P00AtanH4 = N3.frac (3320805360219497891380703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ad813bace1340d01
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-415627080081371006809 : Int) * (3320805360219497891380703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1380216635386595343238503216891340326224206727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH4) = N3.frac (-1380216635386595343238503216891340326224206727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1380216635386595343238503216891340326224206727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033379864537255638982630379913761801837513162575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH4)) = N3.frac (9033379864537255638982630379913761801837513162575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033379864537255638982630379913761801837513162575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033379864537255638982630379913761801837513162575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH4)) = q11EdgeS001G005082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P00AtanDown ^ 2) 3 2 q11EdgeS001G005082P00AtanH4 q11EdgeS001G005082P00AtanH3 q11EdgeS001G005082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e383485128aedb94 : q11EdgeS001G005082P00AtanH2 = N3.frac (19112868286821625467134596103423131170534524284863147846294199561126782637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanH2_exact : hsum (-q11EdgeS001G005082P00AtanDown ^ 2) 2 4 = q11EdgeS001G005082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge8 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (-415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P00AtanH2 = N3.frac (19112868286821625467134596103423131170534524284863147846294199561126782637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e383485128aedb94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P00AtanH3 = N3.frac (9033379864537255638982630379913761801837513162575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_287a83d26a96287d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-415627080081371006809 : Int) * (9033379864537255638982630379913761801837513162575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3754517296363470326909429361756676731989957198632736923263517448973175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH3) = N3.frac (-3754517296363470326909429361756676731989957198632736923263517448973175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3754517296363470326909429361756676731989957198632736923263517448973175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19112868286821625467134596103423131170534524284863147846294199561126782637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH3)) = N3.frac (19112868286821625467134596103423131170534524284863147846294199561126782637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19112868286821625467134596103423131170534524284863147846294199561126782637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19112868286821625467134596103423131170534524284863147846294199561126782637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH3)) = q11EdgeS001G005082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P00AtanDown ^ 2) 2 3 q11EdgeS001G005082P00AtanH3 q11EdgeS001G005082P00AtanH2 q11EdgeS001G005082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d442da3e2f08114f : q11EdgeS001G005082P00AtanH1 = N3.frac (9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanH1_exact : hsum (-q11EdgeS001G005082P00AtanDown ^ 2) 1 5 = q11EdgeS001G005082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge8 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (-415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P00AtanH1 = N3.frac (9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d442da3e2f08114f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P00AtanH2 = N3.frac (19112868286821625467134596103423131170534524284863147846294199561126782637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e383485128aedb94
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-415627080081371006809 : Int) * (19112868286821625467134596103423131170534524284863147846294199561126782637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-7943825638031508009265270796299791038117354842392423254716722043562385175116662201667589975333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH2) = N3.frac (-7943825638031508009265270796299791038117354842392423254716722043562385175116662201667589975333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-7943825638031508009265270796299791038117354842392423254716722043562385175116662201667589975333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH2)) = N3.frac (9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH2)) = q11EdgeS001G005082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P00AtanDown ^ 2) 1 4 q11EdgeS001G005082P00AtanH2 q11EdgeS001G005082P00AtanH1 q11EdgeS001G005082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5305ce64034ccd17 : q11EdgeS001G005082P00AtanH0 = N3.frac (8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanH0_exact : hsum (-q11EdgeS001G005082P00AtanDown ^ 2) 0 6 = q11EdgeS001G005082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge8 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (-415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P00AtanH0 = N3.frac (8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5305ce64034ccd17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P00AtanH1 = N3.frac (9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d442da3e2f08114f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-415627080081371006809 : Int) * (9629028934083262027796399067585859163517053439383912066154787406998093018249257694347243388195547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4002085179892062452447243305612185229218045648401753570836406295491527431286114968907052984590946851164000085160479523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH1) = N3.frac (-4002085179892062452447243305612185229218045648401753570836406295491527431286114968907052984590946851164000085160479523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4002085179892062452447243305612185229218045648401753570836406295491527431286114968907052984590946851164000085160479523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH1)) = N3.frac (8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P00AtanDown ^ 2)) * q11EdgeS001G005082P00AtanH1)) = q11EdgeS001G005082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P00AtanDown ^ 2) 0 5 q11EdgeS001G005082P00AtanH1 q11EdgeS001G005082P00AtanH0 q11EdgeS001G005082P00AtanH1_exact hBridge33
theorem q11EdgeS001G005082P00AtanP0_exact : (q11EdgeS001G005082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aee0409aed58a2d7 : q11EdgeS001G005082P00AtanP1 = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanP1_exact : (q11EdgeS001G005082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P00AtanP1 = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aee0409aed58a2d7
  have hBridge2 : q11EdgeS001G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge10 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (415627080081371006809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P00AtanP0 * (q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415627080081371006809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (415627080081371006809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P00AtanP0 * (q11EdgeS001G005082P00AtanDown ^ 2)) = q11EdgeS001G005082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00AtanDown ^ 2) 0 q11EdgeS001G005082P00AtanP0 q11EdgeS001G005082P00AtanP1 q11EdgeS001G005082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a589c667f8b6e84 : q11EdgeS001G005082P00AtanP2 = N3.frac (172745869696966387919990816189110324362481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanP2_exact : (q11EdgeS001G005082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P00AtanP2 = N3.frac (172745869696966387919990816189110324362481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a589c667f8b6e84
  have hBridge2 : q11EdgeS001G005082P00AtanP1 = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aee0409aed58a2d7
  have hBridge3 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge10 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (415627080081371006809 : Int) * (415627080081371006809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (172745869696966387919990816189110324362481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P00AtanP1 * (q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (172745869696966387919990816189110324362481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172745869696966387919990816189110324362481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (172745869696966387919990816189110324362481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P00AtanP1 * (q11EdgeS001G005082P00AtanDown ^ 2)) = q11EdgeS001G005082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00AtanDown ^ 2) 1 q11EdgeS001G005082P00AtanP1 q11EdgeS001G005082P00AtanP2 q11EdgeS001G005082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d9104657bf5cf27e : q11EdgeS001G005082P00AtanP3 = N3.frac (71797861418267130008671535277578359963972403220831640035133129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanP3_exact : (q11EdgeS001G005082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P00AtanP3 = N3.frac (71797861418267130008671535277578359963972403220831640035133129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9104657bf5cf27e
  have hBridge2 : q11EdgeS001G005082P00AtanP2 = N3.frac (172745869696966387919990816189110324362481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a589c667f8b6e84
  have hBridge3 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge10 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172745869696966387919990816189110324362481 : Int) * (415627080081371006809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (71797861418267130008671535277578359963972403220831640035133129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P00AtanP2 * (q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (71797861418267130008671535277578359963972403220831640035133129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71797861418267130008671535277578359963972403220831640035133129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (71797861418267130008671535277578359963972403220831640035133129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P00AtanP2 * (q11EdgeS001G005082P00AtanDown ^ 2)) = q11EdgeS001G005082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00AtanDown ^ 2) 2 q11EdgeS001G005082P00AtanP2 q11EdgeS001G005082P00AtanP3 q11EdgeS001G005082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cef97122406cfdcc : q11EdgeS001G005082P00AtanP4 = N3.frac (29841135497361290175821977919453382949131067584916301136583864729474774839080475361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanP4_exact : (q11EdgeS001G005082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P00AtanP4 = N3.frac (29841135497361290175821977919453382949131067584916301136583864729474774839080475361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cef97122406cfdcc
  have hBridge2 : q11EdgeS001G005082P00AtanP3 = N3.frac (71797861418267130008671535277578359963972403220831640035133129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9104657bf5cf27e
  have hBridge3 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge10 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71797861418267130008671535277578359963972403220831640035133129 : Int) * (415627080081371006809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (29841135497361290175821977919453382949131067584916301136583864729474774839080475361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P00AtanP3 * (q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (29841135497361290175821977919453382949131067584916301136583864729474774839080475361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29841135497361290175821977919453382949131067584916301136583864729474774839080475361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (29841135497361290175821977919453382949131067584916301136583864729474774839080475361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P00AtanP3 * (q11EdgeS001G005082P00AtanDown ^ 2)) = q11EdgeS001G005082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00AtanDown ^ 2) 3 q11EdgeS001G005082P00AtanP3 q11EdgeS001G005082P00AtanP4 q11EdgeS001G005082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7cf2b5b6d6d558b1 : q11EdgeS001G005082P00AtanP5 = N3.frac (12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanP5_exact : (q11EdgeS001G005082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P00AtanP5 = N3.frac (12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7cf2b5b6d6d558b1
  have hBridge2 : q11EdgeS001G005082P00AtanP4 = N3.frac (29841135497361290175821977919453382949131067584916301136583864729474774839080475361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cef97122406cfdcc
  have hBridge3 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge10 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29841135497361290175821977919453382949131067584916301136583864729474774839080475361 : Int) * (415627080081371006809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P00AtanP4 * (q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P00AtanP4 * (q11EdgeS001G005082P00AtanDown ^ 2)) = q11EdgeS001G005082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00AtanDown ^ 2) 4 q11EdgeS001G005082P00AtanP4 q11EdgeS001G005082P00AtanP5 q11EdgeS001G005082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73de24c8185ee76c : q11EdgeS001G005082P00AtanP6 = N3.frac (5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanP6_exact : (q11EdgeS001G005082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P00AtanP6 = N3.frac (5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73de24c8185ee76c
  have hBridge2 : q11EdgeS001G005082P00AtanP5 = N3.frac (12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7cf2b5b6d6d558b1
  have hBridge3 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20386934053 : Int) * (20386934053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (415627080081371006809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P00AtanDown ^ 2) = (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanDown) := pow_two q11EdgeS001G005082P00AtanDown
  have hBridge10 : (q11EdgeS001G005082P00AtanDown ^ 2) = N3.frac (415627080081371006809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12402784013080823980553652426916719723724823035113242886884696398106650695926114705728935119898887733049 : Int) * (415627080081371006809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P00AtanP5 * (q11EdgeS001G005082P00AtanDown ^ 2)) = N3.frac (5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P00AtanP5 * (q11EdgeS001G005082P00AtanDown ^ 2)) = q11EdgeS001G005082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P00AtanDown ^ 2) 5 q11EdgeS001G005082P00AtanP5 q11EdgeS001G005082P00AtanP6 q11EdgeS001G005082P00AtanP5_exact hBridge19
def q11EdgeS001G005082P00AtanSeries : QI := ⟨((699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Rat) / (45045 * 2 ^ 507)), ((699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082P00AtanShifted : QI := ⟨((699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Rat) / (45045 * 2 ^ 507)), ((699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082P00AtanPositive : QI := ⟨((552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471 : Rat) / (859165191650390625 * 2 ^ 507)), ((552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G005082P00AtanValue : QI := ⟨((1686353633333 : Rat) / 1099511627776), ((1686353633335 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_49fb2bed45a9cd57 : q11EdgeS001G005082P00AtanSeries.lo = N3.frac (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c622229b0eb7de1d : q11EdgeS001G005082P00AtanSeries.hi = N3.frac (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanSeries_exact : atser q11EdgeS001G005082P00AtanRatio = q11EdgeS001G005082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P00AtanRatio q11EdgeS001G005082P00AtanDown q11EdgeS001G005082P00AtanUp q11EdgeS001G005082P00AtanH0 q11EdgeS001G005082P00AtanP6 q11EdgeS001G005082P00AtanSeries
    q11EdgeS001G005082P00AtanDown_exact q11EdgeS001G005082P00AtanUp_exact q11EdgeS001G005082P00AtanH0_exact q11EdgeS001G005082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P00AtanDown = N3.frac (20386934053) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082P00AtanUp = N3.frac (40773868107) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P00AtanH0 = N3.frac (8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5305ce64034ccd17
  have hBridge7 : q11EdgeS001G005082P00AtanP6 = N3.frac (5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73de24c8185ee76c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20386934053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20386934053 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20386934053 : Int) * (8733786808932547647662552689302235612185264934970015699513377139030039732615935310218320631698687945654113823045279036637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (178055135706669160218176741274442476011089079447567043598353883924723232414810826346334999750850452514676466458579815352901889899761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanH0) = N3.frac (178055135706669160218176741274442476011089079447567043598353883924723232414810826346334999750850452514676466458579815352901889899761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20386934053 : Int) * (5154932904236691697410447414723271357170614697116011784439176393666350204735972999373565043673808814684586992037456753330641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (105093277166313197937999422317187674403061130499576701539732340727310248509155329815017480856884005148304773002209266935991266171217973 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanP6) = N3.frac (105093277166313197937999422317187674403061130499576701539732340727310248509155329815017480856884005148304773002209266935991266171217973) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (105093277166313197937999422317187674403061130499576701539732340727310248509155329815017480856884005148304773002209266935991266171217973 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (105093277166313197937999422317187674403061130499576701539732340727310248509155329815017480856884005148304773002209266935991266171217973 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanP6) / (13 : Rat)) = N3.frac (105093277166313197937999422317187674403061130499576701539732340727310248509155329815017480856884005148304773002209266935991266171217973) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((178055135706669160218176741274442476011089079447567043598353883924723232414810826346334999750850452514676466458579815352901889899761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (105093277166313197937999422317187674403061130499576701539732340727310248509155329815017480856884005148304773002209266935991266171217973 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanH0) - ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanP6) / (13 : Rat))) = N3.frac (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((178055135706669160218176741274442476011089079447567043598353883924723232414810826346334999750850452514676466458579815352901889899761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (105093277166313197937999422317187674403061130499576701539732340727310248509155329815017480856884005148304773002209266935991266171217973 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (699580215330031878382908462369268172891171343860801326423017402525936772198711700294751227102365674403560479237567897597056337971395560159336133778390054237 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanH0) + ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanP6) / (13 : Rat))) = N3.frac (699580215330031878382908462369268172891171343860801326423017402525936772198711700294751227102365674403560479237567897597056337971395560159336133778390054237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40773868107 : Int) * 549755813888 - (20386934053 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G005082P00AtanUp - q11EdgeS001G005082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((699580215330031878382908462369268172891171343860801326423017402525936772198711700294751227102365674403560479237567897597056337971395560159336133778390054237 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanH0) + ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P00AtanUp - q11EdgeS001G005082P00AtanDown)) = N3.frac (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P00AtanSeries.lo = N3.frac (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49fb2bed45a9cd57
  have hBridge52 : q11EdgeS001G005082P00AtanSeries.hi = N3.frac (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c622229b0eb7de1d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanH0) - ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanP6) / (13 : Rat))) = q11EdgeS001G005082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanH0) + ((q11EdgeS001G005082P00AtanDown * q11EdgeS001G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P00AtanUp - q11EdgeS001G005082P00AtanDown)) = q11EdgeS001G005082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_293054be432f3d49 : q11EdgeS001G005082P00AtanShifted.lo = N3.frac (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bedc9688e497faa6 : q11EdgeS001G005082P00AtanShifted.hi = N3.frac (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanShifted_exact : atanS q11EdgeS001G005082P00AtanReduced = q11EdgeS001G005082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P00AtanReduced q11EdgeS001G005082P00AtanRatio q11EdgeS001G005082P00AtanIndex q11EdgeS001G005082P00AtanSeries q11EdgeS001G005082P00AtanShifted
    q11EdgeS001G005082P00AtanIndex_exact q11EdgeS001G005082P00AtanRatio_exact q11EdgeS001G005082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P00AtanSeries.lo = N3.frac (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49fb2bed45a9cd57
  have hBridge5 : q11EdgeS001G005082P00AtanSeries.hi = N3.frac (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c622229b0eb7de1d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P00AtanSeries.lo) = N3.frac (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P00AtanSeries.hi) = N3.frac (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P00AtanShifted.lo = N3.frac (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_293054be432f3d49
  have hBridge17 : q11EdgeS001G005082P00AtanShifted.hi = N3.frac (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bedc9688e497faa6
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P00AtanSeries.lo) = q11EdgeS001G005082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P00AtanSeries.hi) = q11EdgeS001G005082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e9ba2a9d761928e9 : q11EdgeS001G005082P00AtanPositive.lo = N3.frac (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c1f693c65349e53 : q11EdgeS001G005082P00AtanPositive.hi = N3.frac (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P00AtanPositive_exact : atanP q11EdgeS001G005082P00AtanMagnitude = q11EdgeS001G005082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P00AtanMagnitude q11EdgeS001G005082P00AtanReduced q11EdgeS001G005082P00AtanShifted q11EdgeS001G005082P00AtanPositive
    q11EdgeS001G005082P00AtanReduced_exact q11EdgeS001G005082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P00AtanMagnitude = N3.frac (10779561052551019317831) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (10779561052551019317831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10379815938901019317830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P00AtanShifted.lo = N3.frac (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_293054be432f3d49
  have hBridge24 : q11EdgeS001G005082P00AtanShifted.hi = N3.frac (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bedc9688e497faa6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (699580215347197303608614501195267202092347268695084236986535911496939057995382216649137987644152684707820122284552077786553867430419663438690814053246235997 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P00AtanShifted.hi) = N3.frac (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (699580215330031877654612051606717711180835347202690742809803768163870230528366579054491204933919238785489336899361741919304261066085340292916659211849501347 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P00AtanShifted.lo) = N3.frac (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P00AtanPositive.lo = N3.frac (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9ba2a9d761928e9
  have hBridge46 : q11EdgeS001G005082P00AtanPositive.hi = N3.frac (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c1f693c65349e53
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P00AtanShifted.hi) = q11EdgeS001G005082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P00AtanShifted.lo) = q11EdgeS001G005082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P00AtanValue_exact : atanI q11EdgeS001G005082P00AtanArgument = q11EdgeS001G005082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P00AtanArgument q11EdgeS001G005082P00AtanMagnitude q11EdgeS001G005082P00AtanPositive q11EdgeS001G005082P00AtanValue
    q11EdgeS001G005082P00AtanMagnitude_exact q11EdgeS001G005082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P00AtanArgument = N3.frac (10779561052551019317831) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (10779561052551019317831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779561052551019317831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P00AtanPositive.lo = N3.frac (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9ba2a9d761928e9
  have hBridge10 : q11EdgeS001G005082P00AtanPositive.hi = N3.frac (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c1f693c65349e53
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686353633333 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 145303322422813194477264067264975150106440860232385555975376383272022461603134333516655179841208304505834851921633346501362048830177417739649132562443345742201263275114496 rfl
  have hInt13 : (552119773809094214759002405976723534064814123785739550726124295552139490115376203511998703487619459632780575084547040616198340003166912435195961267078035211690153069632471 : Int) * 1099511627776 < ((1686353633333 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 214681736006585512882951093608069781074219884308654125280177473358569205533214702920641942494778884846854822606017882499151113574874846738102780341031854257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P00AtanPositive.lo) = N3.frac (1686353633333) 1099511627776 := root129_rdn_cert (1686353633333 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686353633335 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145303339675334726556039539545222928307516814508738517079855333106009660317354066878016441288608101161381420586019381381040664564996580677807980117575487210190240871350271 rfl
  have hInt17 : (552119773809421619278052439026220485848065851168862891039390196613198204670545720033208736994013360079293743461905197995976650557742087280336126162839653930204706091181097 : Int) * 1099511627776 ≤ (1686353633335 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 214681718754063980804175621327822002873143930032301164175698523524582006818994969559280681047379088191308253941631847619472497840055683799943932785899712789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G005082P00AtanPositive.hi) = N3.frac (1686353633335) 1099511627776 := root129_rup_cert (1686353633335 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P00AtanValue.lo = N3.frac (1686353633333) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082P00AtanValue.hi = N3.frac (1686353633335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686353633333 : Int) * 1099511627776 = (1686353633333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P00AtanPositive.lo) = q11EdgeS001G005082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686353633335 : Int) * 1099511627776 = (1686353633335 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P00AtanPositive.hi) = q11EdgeS001G005082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P00 : EV := ⟨⟨((-25960469259 : Rat) / 68719476736), ((-207683754071 : Rat) / 549755813888)⟩, ⟨((844076315037 : Rat) / 1099511627776), ((1688152630075 : Rat) / 2199023255552)⟩, ⟨((1686353633333 : Rat) / 1099511627776), ((1686353633335 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082P00AtU_exact : edge q11EdgeS001G005082P00U q11EdgeS001G005082Y = q11EdgeS001G005082P00 := by
  refine q11Edge082_exact q11EdgeS001G005082P00U q11EdgeS001G005082Y q11EdgeS001G005082P00LogArgument q11EdgeS001G005082P00AtanArgument q11EdgeS001G005082P00LogValue q11EdgeS001G005082P00AtanValue q11EdgeS001G005082P00
    q11EdgeS001G005082P00LogArgument_exact q11EdgeS001G005082P00AtanArgument_exact q11EdgeS001G005082P00LogValue_exact q11EdgeS001G005082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P00U = N3.frac (10779561052551019317831) (5006094321461720845000) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (5006094321461720845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006094321461720844999 rfl
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (10779561052551019317831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779561052551019317831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P00LogValue.lo = N3.frac (844076315037) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G005082P00LogValue.hi = N3.frac (1688152630075) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844076315037 : Int) * (1099511627776 : Int) = (844076315037 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.lo) = N3.frac (844076315037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1688152630075 : Int) * (2199023255552 : Int) = (1688152630075 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.hi) = N3.frac (1688152630075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P00AtanValue.lo = N3.frac (1686353633333) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082P00AtanValue.hi = N3.frac (1686353633335) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844076315037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255435312739 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.lo) - (1 : Rat)) = N3.frac (-255435312739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10779561052551019317831 : Int) * (-255435312739 : Int) * (5504258916190566897960060190720000 : Int) = (-2753480548647513633203391924149109 : Int) * 5006094321461720845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2753480548647513633203391924149109) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1686353633333 : Int) * (8600404556547760778062594048 : Int) = (1053299413766860177024140625 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P00AtanValue.lo) = N3.frac (1053299413766860177024140625) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2753480548647513633203391924149109 : Int) * 8600404556547760778062594048 + (1053299413766860177024140625 : Int) * 5504258916190566897960060190720000) * (5504258916190566897960060190720000 : Int) = (-2079368923836723119907941924149109 : Int) * 5504258916190566897960060190720000 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P00AtanValue.lo)) = N3.frac (-2079368923836723119907941924149109) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1688152630075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510870625477 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.hi) - (1 : Rat)) = N3.frac (-510870625477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10779561052551019317831 : Int) * (-510870625477 : Int) * (11008517832381133795920120381440000 : Int) = (-5506961097284247705354232828980387 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5506961097284247705354232828980387) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1686353633335 : Int) * (8600404556547760778062594048 : Int) = (1053299413768109380504296875 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P00AtanValue.hi) = N3.frac (1053299413768109380504296875) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5506961097284247705354232828980387 : Int) * 8600404556547760778062594048 + (1053299413768109380504296875 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (-4158737847661067698308732828980387 : Int) * 11008517832381133795920120381440000 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P00AtanValue.hi)) = N3.frac (-4158737847661067698308732828980387) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5504258916190566897960060190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-415367508144 : Int) * 5504258916190566897960060190720000 ≤ (-2079368923836723119907941924149109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2925104628607661964359432893628416 rfl
  have hInt80 : (-2079368923836723119907941924149109 : Int) * 1099511627776 < ((-415367508144 : Int)+1) * 5504258916190566897960060190720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579154287582904933600627297091583 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P00AtanValue.lo))) = N3.frac (-415367508144) 1099511627776 := root129_rdn_cert (-415367508144 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-415367508142 : Int)-1) * 11008517832381133795920120381440000 < (-4158737847661067698308732828980387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8452041746854587727204729317490687 rfl
  have hInt84 : (-4158737847661067698308732828980387 : Int) * 1099511627776 ≤ (-415367508142 : Int) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2556476085526546068715391063949312 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P00AtanValue.hi))) = N3.frac (-415367508142) 1099511627776 := root129_rup_cert (-415367508142 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P00.g.lo = N3.frac (-25960469259) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-415367508144 : Int) * 68719476736 = (-25960469259 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P00AtanValue.lo))) = q11EdgeS001G005082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P00.g.hi = N3.frac (-207683754071) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-415367508142 : Int) * 549755813888 = (-207683754071 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P00AtanValue.hi))) = q11EdgeS001G005082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P00.l.lo = N3.frac (844076315037) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844076315037 : Int) * 1099511627776 = (844076315037 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.lo) = q11EdgeS001G005082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P00.l.hi = N3.frac (1688152630075) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1688152630075 : Int) * 2199023255552 = (1688152630075 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P00LogValue.hi) = q11EdgeS001G005082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P00.a.lo = N3.frac (1686353633333) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686353633333 : Int) * 1099511627776 = (1686353633333 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082P00AtanValue.lo = q11EdgeS001G005082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P00.a.hi = N3.frac (1686353633335) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686353633335 : Int) * 1099511627776 = (1686353633335 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082P00AtanValue.hi = q11EdgeS001G005082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P00_exact : edge (q11EdgeS001G005082X - pinnedEdge 0) q11EdgeS001G005082Y = q11EdgeS001G005082P00 := by
  rw [q11EdgeS001G005082P00U_exact]
  exact q11EdgeS001G005082P00AtU_exact

end Li2Lean.P0.Q11Data
end
