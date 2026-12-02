/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082P08U : Rat := ((5780268911641010682199 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082P08LogArgument : Rat := ((33443925490138574445380956325271227375475601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082P08AtanArgument : Rat := ((5780268911641010682199 : Rat) / 180046658550000000000)
theorem q11EdgeS000G020082P08U_exact : q11EdgeS000G020082X - pinnedEdge 8 = q11EdgeS000G020082P08U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (40 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (5780268911641010682199 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 8) = N3.frac (5780268911641010682199) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P08U = N3.frac (5780268911641010682199) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5780268911641010682199 : Int) * 5001236315068554005000 = (5780268911641010682199 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 8) = q11EdgeS000G020082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P08LogArgument_exact : q11EdgeS000G020082P08U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P08LogArgument := by
  have hBridge1 : q11EdgeS000G020082P08U = N3.frac (5780268911641010682199) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5780268911641010682199 : Int) * (5780268911641010682199 : Int) * (25012364679160488783694082801601540025000000 : Int) = (33411508690883554157278456325271227375475601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082P08U * q11EdgeS000G020082P08U) = N3.frac (33411508690883554157278456325271227375475601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08U ^ 2) = (q11EdgeS000G020082P08U * q11EdgeS000G020082P08U) := pow_two q11EdgeS000G020082P08U
  have hBridge8 : (q11EdgeS000G020082P08U ^ 2) = N3.frac (33411508690883554157278456325271227375475601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33411508690883554157278456325271227375475601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (33443925490138574445380956325271227375475601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P08U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (33443925490138574445380956325271227375475601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P08LogArgument = N3.frac (33443925490138574445380956325271227375475601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33443925490138574445380956325271227375475601 : Int) * 25012364679160488783694082801601540025000000 = (33443925490138574445380956325271227375475601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082P08U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P08AtanArgument_exact : q11EdgeS000G020082P08U / q11EdgeS000G020082Y = q11EdgeS000G020082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P08U = N3.frac (5780268911641010682199) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5780268911641010682199 : Int) * 1000247263013710801 * (180046658550000000000 : Int) = (5780268911641010682199 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P08U / q11EdgeS000G020082Y) = N3.frac (5780268911641010682199) (180046658550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P08AtanArgument = N3.frac (5780268911641010682199) (180046658550000000000) := rfl
  have hInt10 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5780268911641010682199 : Int) * 180046658550000000000 = (5780268911641010682199 : Int) * 180046658550000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P08U / q11EdgeS000G020082Y) = q11EdgeS000G020082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P08LogK : Int := 1
def q11EdgeS000G020082P08LogDown : Rat := ((22971129371 : Rat) / 34359738368)
def q11EdgeS000G020082P08LogUp : Rat := ((735076139873 : Rat) / 1099511627776)
def q11EdgeS000G020082P08LogY : Rat := ((-11388608997 : Rat) / 57330867739)
theorem q11EdgeS000G020082P08LogK_exact : logRed q11EdgeS000G020082P08LogArgument = q11EdgeS000G020082P08LogK := by
  have hBridge1 : q11EdgeS000G020082P08LogArgument = N3.frac (33443925490138574445380956325271227375475601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5691550189207293455654166150515296778884401 : Int) * 33443925490138574445380956325271227375475601 + (-7610147336841949161653965256549137259759663 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P08LogArgument.num = (33443925490138574445380956325271227375475601 : Int) ∧ q11EdgeS000G020082P08LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (5691550189207293455654166150515296778884401) (-7610147336841949161653965256549137259759663) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33443925490138574445380956325271227375475601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33443925490138574445380956325271227375475601 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33443925490138574445380956325271227375475601 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33443925490138574445380956325271227375475601 : Int) * 1 * (25012364679160488783694082801601540025000000 : Int) = (33443925490138574445380956325271227375475601 : Int) * 25012364679160488783694082801601540025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P08LogArgument / pow2z (0 : Int)) = N3.frac (33443925490138574445380956325271227375475601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt41 : (4 : Int) * 25012364679160488783694082801601540025000000 < (33443925490138574445380956325271227375475601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282317753773768201366537769407522026426802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G020082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33443925490138574445380956325271227375475601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G020082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G020082P08LogDown_exact : rdn (q11EdgeS000G020082P08LogArgument / pow2z q11EdgeS000G020082P08LogK) = q11EdgeS000G020082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogArgument = N3.frac (33443925490138574445380956325271227375475601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50024729358320977567388165603203080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33443925490138574445380956325271227375475601 : Int) * 1 * (50024729358320977567388165603203080050000000 : Int) = (33443925490138574445380956325271227375475601 : Int) * 25012364679160488783694082801601540025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P08LogArgument / pow2z q11EdgeS000G020082P08LogK) = N3.frac (33443925490138574445380956325271227375475601) (50024729358320977567388165603203080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50024729358320977567388165603203080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735076139872 : Int) * 50024729358320977567388165603203080050000000 ≤ (33443925490138574445380956325271227375475601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25426910851774168972924014251577644081893376 rfl
  have hInt18 : (33443925490138574445380956325271227375475601 : Int) * 1099511627776 < ((735076139872 : Int)+1) * 50024729358320977567388165603203080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24597818506546808594464151351625435968106623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P08LogArgument / pow2z q11EdgeS000G020082P08LogK)) = N3.frac (735076139872) 1099511627776 := root129_rdn_cert (735076139872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P08LogDown = N3.frac (22971129371) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735076139872 : Int) * 34359738368 = (22971129371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P08LogArgument / pow2z q11EdgeS000G020082P08LogK)) = q11EdgeS000G020082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P08LogUp_exact : rup (q11EdgeS000G020082P08LogArgument / pow2z q11EdgeS000G020082P08LogK) = q11EdgeS000G020082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogArgument = N3.frac (33443925490138574445380956325271227375475601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50024729358320977567388165603203080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33443925490138574445380956325271227375475601 : Int) * 1 * (50024729358320977567388165603203080050000000 : Int) = (33443925490138574445380956325271227375475601 : Int) * 25012364679160488783694082801601540025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P08LogArgument / pow2z q11EdgeS000G020082P08LogK) = N3.frac (33443925490138574445380956325271227375475601) (50024729358320977567388165603203080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50024729358320977567388165603203080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735076139873 : Int)-1) * 50024729358320977567388165603203080050000000 < (33443925490138574445380956325271227375475601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25426910851774168972924014251577644081893375 rfl
  have hInt18 : (33443925490138574445380956325271227375475601 : Int) * 1099511627776 ≤ (735076139873 : Int) * 50024729358320977567388165603203080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24597818506546808594464151351625435968106624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P08LogArgument / pow2z q11EdgeS000G020082P08LogK)) = N3.frac (735076139873) 1099511627776 := root129_rup_cert (735076139873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P08LogUp = N3.frac (735076139873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735076139873 : Int) * 1099511627776 = (735076139873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P08LogArgument / pow2z q11EdgeS000G020082P08LogK)) = q11EdgeS000G020082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P08LogY_exact : logCoordinate q11EdgeS000G020082P08LogDown = q11EdgeS000G020082P08LogY := by
  have hBridge1 : q11EdgeS000G020082P08LogDown = N3.frac (22971129371) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((22971129371 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-11388608997 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P08LogDown - (1 : Rat)) = N3.frac (-11388608997) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((22971129371 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57330867739 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P08LogDown + (1 : Rat)) = N3.frac (57330867739) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11388608997 : Int) * 34359738368 * (57330867739 : Int) = (-11388608997 : Int) * 34359738368 * (57330867739 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P08LogDown - (1 : Rat)) / (q11EdgeS000G020082P08LogDown + (1 : Rat))) = N3.frac (-11388608997) (57330867739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P08LogDown = ((q11EdgeS000G020082P08LogDown - (1 : Rat)) / (q11EdgeS000G020082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P08LogDown = N3.frac (-11388608997) (57330867739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt23 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11388608997 : Int) * 57330867739 = (-11388608997 : Int) * 57330867739 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P08LogDown = q11EdgeS000G020082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P08LogH0 : Rat := ((149678185196687355810367331139009800850429431682073320051363583798044474672484499490628458167386450453633900972 : Rat) / 147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385)
def q11EdgeS000G020082P08LogH1 : Rat := ((46028151472736310742873934259700636641513578688834797863584912425048490620981714900550529 : Rat) / 134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555)
def q11EdgeS000G020082P08LogH2 : Rat := ((2813653505481033189341231456660538204273494556919074086574932754272 : Rat) / 13670733601548857698352641385749129025498805514386506526387517110985)
def q11EdgeS000G020082P08LogH3 : Rat := ((122600664370745887642170222382252952348372935 : Rat) / 831849549517444258258161761727378080621375357)
def q11EdgeS000G020082P08LogH4 : Rat := ((37322416086752764807412 : Rat) / 325396011174964386239979)
def q11EdgeS000G020082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P08LogP1 : Rat := ((129700414886549346009 : Rat) / 3286828395706710972121)
def q11EdgeS000G020082P08LogP2 : Rat := ((16822197621743031203562838360985604228081 : Rat) / 10803240902823951405950152749706208839238641)
def q11EdgeS000G020082P08LogP3 : Rat := ((2181846010843594848707457882606828816089821014602915823078729 : Rat) / 35508398965061968047669198404543192274022871465938977990616927561)
def q11EdgeS000G020082P08LogP4 : Rat := ((282986332824976895131359187769827181459975629761744784958541767668731143868942561 : Rat) / 116710014004448464664721088636915001042906536448590828305921328550967006688152547526881)
def q11EdgeS000G020082P08LogP5 : Rat := ((36703444774622641134440346875692186208425682556302184345816595694687788519519828059781771460935589049 : Rat) / 383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601)
def q11EdgeS000G020082P08LogP6 : Rat := ((4760452015034108210129493545583274456665915418056209854525872482833484179910392727981314405244387570941113248664132255441 : Rat) / 1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721)
theorem q11EdgeS000G020082P08LogH6_exact : hsum (q11EdgeS000G020082P08LogY ^ 2) 6 0 = q11EdgeS000G020082P08LogH6 := by
  have hBridge1 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt2 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge6 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge8 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P08LogH5_exact : hsum (q11EdgeS000G020082P08LogY ^ 2) 5 1 = q11EdgeS000G020082P08LogH5 := by
  have hBridge1 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt2 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge6 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge8 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129700414886549346009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3286828395706710972121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH6)) = q11EdgeS000G020082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 5 0 q11EdgeS000G020082P08LogH6 q11EdgeS000G020082P08LogH5 q11EdgeS000G020082P08LogH6_exact hBridge32
theorem q11EdgeS000G020082P08LogH4_exact : hsum (q11EdgeS000G020082P08LogY ^ 2) 4 2 = q11EdgeS000G020082P08LogH4 := by
  have hBridge1 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt2 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge6 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge8 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogH4 = N3.frac (37322416086752764807412) (325396011174964386239979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36155112352773820693331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129700414886549346009 : Int) * (1 : Int) * (36155112352773820693331 : Int) = (129700414886549346009 : Int) * 3286828395706710972121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH5) = N3.frac (129700414886549346009) (36155112352773820693331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36155112352773820693331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (325396011174964386239979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36155112352773820693331 + (129700414886549346009 : Int) * 9) * (325396011174964386239979 : Int) = (37322416086752764807412 : Int) * 9 * 36155112352773820693331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH5)) = N3.frac (37322416086752764807412) (325396011174964386239979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325396011174964386239979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325396011174964386239979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37322416086752764807412 : Int) * 325396011174964386239979 = (37322416086752764807412 : Int) * 325396011174964386239979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH5)) = q11EdgeS000G020082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 4 1 q11EdgeS000G020082P08LogH5 q11EdgeS000G020082P08LogH4 q11EdgeS000G020082P08LogH5_exact hBridge32
theorem q11EdgeS000G020082P08LogH3_exact : hsum (q11EdgeS000G020082P08LogY ^ 2) 3 3 = q11EdgeS000G020082P08LogH3 := by
  have hBridge1 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt2 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge6 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge8 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogH3 = N3.frac (122600664370745887642170222382252952348372935) (831849549517444258258161761727378080621375357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P08LogH4 = N3.frac (37322416086752764807412) (325396011174964386239979) := rfl
  have hInt19 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (325396011174964386239979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118835649931063465465451680246768297231625051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129700414886549346009 : Int) * (37322416086752764807412 : Int) * (118835649931063465465451680246768297231625051 : Int) = (537859205668917453816934590783522159535412 : Int) * 3286828395706710972121 * 325396011174964386239979 := rfl
  have hBridge23 : ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH4) = N3.frac (537859205668917453816934590783522159535412) (118835649931063465465451680246768297231625051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118835649931063465465451680246768297231625051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (831849549517444258258161761727378080621375357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118835649931063465465451680246768297231625051 + (537859205668917453816934590783522159535412 : Int) * 7) * (831849549517444258258161761727378080621375357 : Int) = (122600664370745887642170222382252952348372935 : Int) * 7 * 118835649931063465465451680246768297231625051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH4)) = N3.frac (122600664370745887642170222382252952348372935) (831849549517444258258161761727378080621375357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (831849549517444258258161761727378080621375357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (831849549517444258258161761727378080621375357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122600664370745887642170222382252952348372935 : Int) * 831849549517444258258161761727378080621375357 = (122600664370745887642170222382252952348372935 : Int) * 831849549517444258258161761727378080621375357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH4)) = q11EdgeS000G020082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 3 2 q11EdgeS000G020082P08LogH4 q11EdgeS000G020082P08LogH3 q11EdgeS000G020082P08LogH4_exact hBridge32
theorem q11EdgeS000G020082P08LogH2_exact : hsum (q11EdgeS000G020082P08LogY ^ 2) 2 4 = q11EdgeS000G020082P08LogH2 := by
  have hBridge1 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt2 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge6 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge8 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogH2 = N3.frac (2813653505481033189341231456660538204273494556919074086574932754272) (13670733601548857698352641385749129025498805514386506526387517110985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P08LogH3 = N3.frac (122600664370745887642170222382252952348372935) (831849549517444258258161761727378080621375357) := rfl
  have hInt19 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (831849549517444258258161761727378080621375357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2734146720309771539670528277149825805099761102877301305277503422197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129700414886549346009 : Int) * (122600664370745887642170222382252952348372935 : Int) * (2734146720309771539670528277149825805099761102877301305277503422197 : Int) = (15901357034252329934140635902142479834746690808354556259485866415 : Int) * 3286828395706710972121 * 831849549517444258258161761727378080621375357 := rfl
  have hBridge23 : ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH3) = N3.frac (15901357034252329934140635902142479834746690808354556259485866415) (2734146720309771539670528277149825805099761102877301305277503422197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2734146720309771539670528277149825805099761102877301305277503422197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13670733601548857698352641385749129025498805514386506526387517110985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2734146720309771539670528277149825805099761102877301305277503422197 + (15901357034252329934140635902142479834746690808354556259485866415 : Int) * 5) * (13670733601548857698352641385749129025498805514386506526387517110985 : Int) = (2813653505481033189341231456660538204273494556919074086574932754272 : Int) * 5 * 2734146720309771539670528277149825805099761102877301305277503422197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH3)) = N3.frac (2813653505481033189341231456660538204273494556919074086574932754272) (13670733601548857698352641385749129025498805514386506526387517110985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13670733601548857698352641385749129025498805514386506526387517110985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13670733601548857698352641385749129025498805514386506526387517110985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2813653505481033189341231456660538204273494556919074086574932754272 : Int) * 13670733601548857698352641385749129025498805514386506526387517110985 = (2813653505481033189341231456660538204273494556919074086574932754272 : Int) * 13670733601548857698352641385749129025498805514386506526387517110985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH3)) = q11EdgeS000G020082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 2 3 q11EdgeS000G020082P08LogH3 q11EdgeS000G020082P08LogH2 q11EdgeS000G020082P08LogH3_exact hBridge32
theorem q11EdgeS000G020082P08LogH1_exact : hsum (q11EdgeS000G020082P08LogY ^ 2) 1 5 = q11EdgeS000G020082P08LogH1 := by
  have hBridge1 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt2 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge6 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge8 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogH1 = N3.frac (46028151472736310742873934259700636641513578688834797863584912425048490620981714900550529) (134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P08LogH2 = N3.frac (2813653505481033189341231456660538204273494556919074086574932754272) (13670733601548857698352641385749129025498805514386506526387517110985) := rfl
  have hInt19 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13670733601548857698352641385749129025498805514386506526387517110985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44933355391712658895917619125212275401519016532707468897779711492122297574938730797849185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129700414886549346009 : Int) * (2813653505481033189341231456660538204273494556919074086574932754272 : Int) * (44933355391712658895917619125212275401519016532707468897779711492122297574938730797849185 : Int) = (364932027007883948985438378162787079998187385375776321935066977642064348680994700900448 : Int) * 3286828395706710972121 * 13670733601548857698352641385749129025498805514386506526387517110985 := rfl
  have hBridge23 : ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH2) = N3.frac (364932027007883948985438378162787079998187385375776321935066977642064348680994700900448) (44933355391712658895917619125212275401519016532707468897779711492122297574938730797849185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44933355391712658895917619125212275401519016532707468897779711492122297574938730797849185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44933355391712658895917619125212275401519016532707468897779711492122297574938730797849185 + (364932027007883948985438378162787079998187385375776321935066977642064348680994700900448 : Int) * 3) * (134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555 : Int) = (46028151472736310742873934259700636641513578688834797863584912425048490620981714900550529 : Int) * 3 * 44933355391712658895917619125212275401519016532707468897779711492122297574938730797849185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH2)) = N3.frac (46028151472736310742873934259700636641513578688834797863584912425048490620981714900550529) (134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46028151472736310742873934259700636641513578688834797863584912425048490620981714900550529 : Int) * 134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555 = (46028151472736310742873934259700636641513578688834797863584912425048490620981714900550529 : Int) * 134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH2)) = q11EdgeS000G020082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 1 4 q11EdgeS000G020082P08LogH2 q11EdgeS000G020082P08LogH1 q11EdgeS000G020082P08LogH2_exact hBridge32
theorem q11EdgeS000G020082P08LogH0_exact : hsum (q11EdgeS000G020082P08LogY ^ 2) 0 6 = q11EdgeS000G020082P08LogH0 := by
  have hBridge1 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt2 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge6 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge8 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P08LogH0 = N3.frac (149678185196687355810367331139009800850429431682073320051363583798044474672484499490628458167386450453633900972) (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P08LogH1 = N3.frac (46028151472736310742873934259700636641513578688834797863584912425048490620981714900550529) (134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555) := rfl
  have hInt19 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129700414886549346009 : Int) * (46028151472736310742873934259700636641513578688834797863584912425048490620981714900550529 : Int) * (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 : Int) = (1989956780824945600780321102031414487846113240406085275664309473961815903427574366391760692616455986336329587 : Int) * 3286828395706710972121 * 134800066175137976687752857375636826204557049598122406693339134476366892724816192393547555 := rfl
  have hBridge23 : ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH1) = N3.frac (1989956780824945600780321102031414487846113240406085275664309473961815903427574366391760692616455986336329587) (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 + (1989956780824945600780321102031414487846113240406085275664309473961815903427574366391760692616455986336329587 : Int) * 1) * (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 : Int) = (149678185196687355810367331139009800850429431682073320051363583798044474672484499490628458167386450453633900972 : Int) * 1 * 147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH1)) = N3.frac (149678185196687355810367331139009800850429431682073320051363583798044474672484499490628458167386450453633900972) (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149678185196687355810367331139009800850429431682073320051363583798044474672484499490628458167386450453633900972 : Int) * 147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 = (149678185196687355810367331139009800850429431682073320051363583798044474672484499490628458167386450453633900972 : Int) * 147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P08LogY ^ 2) * q11EdgeS000G020082P08LogH1)) = q11EdgeS000G020082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 0 5 q11EdgeS000G020082P08LogH1 q11EdgeS000G020082P08LogH0 q11EdgeS000G020082P08LogH1_exact hBridge32
theorem q11EdgeS000G020082P08LogP0_exact : (q11EdgeS000G020082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P08LogP0 := by
  have hBridge1 : q11EdgeS000G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P08LogP1_exact : (q11EdgeS000G020082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P08LogP1 := by
  have hBridge1 : q11EdgeS000G020082P08LogP1 = N3.frac (129700414886549346009) (3286828395706710972121) := rfl
  have hBridge2 : q11EdgeS000G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt4 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge8 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge10 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129700414886549346009 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 1 * 3286828395706710972121 := rfl
  have hBridge15 : (q11EdgeS000G020082P08LogP0 * (q11EdgeS000G020082P08LogY ^ 2)) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129700414886549346009 : Int) * 3286828395706710972121 = (129700414886549346009 : Int) * 3286828395706710972121 := rfl
  have hBridge19 : (q11EdgeS000G020082P08LogP0 * (q11EdgeS000G020082P08LogY ^ 2)) = q11EdgeS000G020082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 0 q11EdgeS000G020082P08LogP0 q11EdgeS000G020082P08LogP1 q11EdgeS000G020082P08LogP0_exact hBridge19
theorem q11EdgeS000G020082P08LogP2_exact : (q11EdgeS000G020082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P08LogP2 := by
  have hBridge1 : q11EdgeS000G020082P08LogP2 = N3.frac (16822197621743031203562838360985604228081) (10803240902823951405950152749706208839238641) := rfl
  have hBridge2 : q11EdgeS000G020082P08LogP1 = N3.frac (129700414886549346009) (3286828395706710972121) := rfl
  have hBridge3 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt4 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge8 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge10 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge9.trans hBridge8
  have hInt11 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10803240902823951405950152749706208839238641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129700414886549346009 : Int) * (129700414886549346009 : Int) * (10803240902823951405950152749706208839238641 : Int) = (16822197621743031203562838360985604228081 : Int) * 3286828395706710972121 * 3286828395706710972121 := rfl
  have hBridge15 : (q11EdgeS000G020082P08LogP1 * (q11EdgeS000G020082P08LogY ^ 2)) = N3.frac (16822197621743031203562838360985604228081) (10803240902823951405950152749706208839238641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10803240902823951405950152749706208839238641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10803240902823951405950152749706208839238641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16822197621743031203562838360985604228081 : Int) * 10803240902823951405950152749706208839238641 = (16822197621743031203562838360985604228081 : Int) * 10803240902823951405950152749706208839238641 := rfl
  have hBridge19 : (q11EdgeS000G020082P08LogP1 * (q11EdgeS000G020082P08LogY ^ 2)) = q11EdgeS000G020082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 1 q11EdgeS000G020082P08LogP1 q11EdgeS000G020082P08LogP2 q11EdgeS000G020082P08LogP1_exact hBridge19
theorem q11EdgeS000G020082P08LogP3_exact : (q11EdgeS000G020082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P08LogP3 := by
  have hBridge1 : q11EdgeS000G020082P08LogP3 = N3.frac (2181846010843594848707457882606828816089821014602915823078729) (35508398965061968047669198404543192274022871465938977990616927561) := rfl
  have hBridge2 : q11EdgeS000G020082P08LogP2 = N3.frac (16822197621743031203562838360985604228081) (10803240902823951405950152749706208839238641) := rfl
  have hBridge3 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt4 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge8 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge10 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge9.trans hBridge8
  have hInt11 : (10803240902823951405950152749706208839238641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35508398965061968047669198404543192274022871465938977990616927561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16822197621743031203562838360985604228081 : Int) * (129700414886549346009 : Int) * (35508398965061968047669198404543192274022871465938977990616927561 : Int) = (2181846010843594848707457882606828816089821014602915823078729 : Int) * 10803240902823951405950152749706208839238641 * 3286828395706710972121 := rfl
  have hBridge15 : (q11EdgeS000G020082P08LogP2 * (q11EdgeS000G020082P08LogY ^ 2)) = N3.frac (2181846010843594848707457882606828816089821014602915823078729) (35508398965061968047669198404543192274022871465938977990616927561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35508398965061968047669198404543192274022871465938977990616927561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35508398965061968047669198404543192274022871465938977990616927561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2181846010843594848707457882606828816089821014602915823078729 : Int) * 35508398965061968047669198404543192274022871465938977990616927561 = (2181846010843594848707457882606828816089821014602915823078729 : Int) * 35508398965061968047669198404543192274022871465938977990616927561 := rfl
  have hBridge19 : (q11EdgeS000G020082P08LogP2 * (q11EdgeS000G020082P08LogY ^ 2)) = q11EdgeS000G020082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 2 q11EdgeS000G020082P08LogP2 q11EdgeS000G020082P08LogP3 q11EdgeS000G020082P08LogP2_exact hBridge19
theorem q11EdgeS000G020082P08LogP4_exact : (q11EdgeS000G020082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P08LogP4 := by
  have hBridge1 : q11EdgeS000G020082P08LogP4 = N3.frac (282986332824976895131359187769827181459975629761744784958541767668731143868942561) (116710014004448464664721088636915001042906536448590828305921328550967006688152547526881) := rfl
  have hBridge2 : q11EdgeS000G020082P08LogP3 = N3.frac (2181846010843594848707457882606828816089821014602915823078729) (35508398965061968047669198404543192274022871465938977990616927561) := rfl
  have hBridge3 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt4 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge8 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge10 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge9.trans hBridge8
  have hInt11 : (35508398965061968047669198404543192274022871465938977990616927561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116710014004448464664721088636915001042906536448590828305921328550967006688152547526881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2181846010843594848707457882606828816089821014602915823078729 : Int) * (129700414886549346009 : Int) * (116710014004448464664721088636915001042906536448590828305921328550967006688152547526881 : Int) = (282986332824976895131359187769827181459975629761744784958541767668731143868942561 : Int) * 35508398965061968047669198404543192274022871465938977990616927561 * 3286828395706710972121 := rfl
  have hBridge15 : (q11EdgeS000G020082P08LogP3 * (q11EdgeS000G020082P08LogY ^ 2)) = N3.frac (282986332824976895131359187769827181459975629761744784958541767668731143868942561) (116710014004448464664721088636915001042906536448590828305921328550967006688152547526881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116710014004448464664721088636915001042906536448590828305921328550967006688152547526881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (116710014004448464664721088636915001042906536448590828305921328550967006688152547526881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282986332824976895131359187769827181459975629761744784958541767668731143868942561 : Int) * 116710014004448464664721088636915001042906536448590828305921328550967006688152547526881 = (282986332824976895131359187769827181459975629761744784958541767668731143868942561 : Int) * 116710014004448464664721088636915001042906536448590828305921328550967006688152547526881 := rfl
  have hBridge19 : (q11EdgeS000G020082P08LogP3 * (q11EdgeS000G020082P08LogY ^ 2)) = q11EdgeS000G020082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 3 q11EdgeS000G020082P08LogP3 q11EdgeS000G020082P08LogP4 q11EdgeS000G020082P08LogP3_exact hBridge19
theorem q11EdgeS000G020082P08LogP5_exact : (q11EdgeS000G020082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P08LogP5 := by
  have hBridge1 : q11EdgeS000G020082P08LogP5 = N3.frac (36703444774622641134440346875692186208425682556302184345816595694687788519519828059781771460935589049) (383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601) := rfl
  have hBridge2 : q11EdgeS000G020082P08LogP4 = N3.frac (282986332824976895131359187769827181459975629761744784958541767668731143868942561) (116710014004448464664721088636915001042906536448590828305921328550967006688152547526881) := rfl
  have hBridge3 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt4 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge8 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge10 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge9.trans hBridge8
  have hInt11 : (116710014004448464664721088636915001042906536448590828305921328550967006688152547526881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282986332824976895131359187769827181459975629761744784958541767668731143868942561 : Int) * (129700414886549346009 : Int) * (383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601 : Int) = (36703444774622641134440346875692186208425682556302184345816595694687788519519828059781771460935589049 : Int) * 116710014004448464664721088636915001042906536448590828305921328550967006688152547526881 * 3286828395706710972121 := rfl
  have hBridge15 : (q11EdgeS000G020082P08LogP4 * (q11EdgeS000G020082P08LogY ^ 2)) = N3.frac (36703444774622641134440346875692186208425682556302184345816595694687788519519828059781771460935589049) (383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36703444774622641134440346875692186208425682556302184345816595694687788519519828059781771460935589049 : Int) * 383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601 = (36703444774622641134440346875692186208425682556302184345816595694687788519519828059781771460935589049 : Int) * 383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601 := rfl
  have hBridge19 : (q11EdgeS000G020082P08LogP4 * (q11EdgeS000G020082P08LogY ^ 2)) = q11EdgeS000G020082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 4 q11EdgeS000G020082P08LogP4 q11EdgeS000G020082P08LogP5 q11EdgeS000G020082P08LogP4_exact hBridge19
theorem q11EdgeS000G020082P08LogP6_exact : (q11EdgeS000G020082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P08LogP6 := by
  have hBridge1 : q11EdgeS000G020082P08LogP6 = N3.frac (4760452015034108210129493545583274456665915418056209854525872482833484179910392727981314405244387570941113248664132255441) (1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721) := rfl
  have hBridge2 : q11EdgeS000G020082P08LogP5 = N3.frac (36703444774622641134440346875692186208425682556302184345816595694687788519519828059781771460935589049) (383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601) := rfl
  have hBridge3 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hInt4 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge8 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge10 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge9.trans hBridge8
  have hInt11 : (383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36703444774622641134440346875692186208425682556302184345816595694687788519519828059781771460935589049 : Int) * (129700414886549346009 : Int) * (1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721 : Int) = (4760452015034108210129493545583274456665915418056209854525872482833484179910392727981314405244387570941113248664132255441 : Int) * 383605788093149117427498727368775029513203424523810999417400712530084827971576428894121292142259725889084601 * 3286828395706710972121 := rfl
  have hBridge15 : (q11EdgeS000G020082P08LogP5 * (q11EdgeS000G020082P08LogY ^ 2)) = N3.frac (4760452015034108210129493545583274456665915418056209854525872482833484179910392727981314405244387570941113248664132255441) (1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4760452015034108210129493545583274456665915418056209854525872482833484179910392727981314405244387570941113248664132255441 : Int) * 1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721 = (4760452015034108210129493545583274456665915418056209854525872482833484179910392727981314405244387570941113248664132255441 : Int) * 1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721 := rfl
  have hBridge19 : (q11EdgeS000G020082P08LogP5 * (q11EdgeS000G020082P08LogY ^ 2)) = q11EdgeS000G020082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08LogY ^ 2) 5 q11EdgeS000G020082P08LogP5 q11EdgeS000G020082P08LogP6 q11EdgeS000G020082P08LogP5_exact hBridge19
def q11EdgeS000G020082P08LogPositive : QI := ⟨((159703997511 : Rat) / 549755813888), ((159703999229 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082P08LogPositive_exact : logPos q11EdgeS000G020082P08LogArgument q11EdgeS000G020082P08LogK = q11EdgeS000G020082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P08LogArgument q11EdgeS000G020082P08LogK q11EdgeS000G020082P08LogDown q11EdgeS000G020082P08LogUp q11EdgeS000G020082P08LogY q11EdgeS000G020082P08LogH0 q11EdgeS000G020082P08LogP6 q11EdgeS000G020082P08LogPositive
    q11EdgeS000G020082P08LogDown_exact q11EdgeS000G020082P08LogUp_exact q11EdgeS000G020082P08LogY_exact q11EdgeS000G020082P08LogH0_exact q11EdgeS000G020082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P08LogDown = N3.frac (22971129371) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G020082P08LogUp = N3.frac (735076139873) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P08LogY = N3.frac (-11388608997) (57330867739) := rfl
  have hBridge7 : q11EdgeS000G020082P08LogH0 = N3.frac (149678185196687355810367331139009800850429431682073320051363583798044474672484499490628458167386450453633900972) (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385) := rfl
  have hBridge8 : q11EdgeS000G020082P08LogP6 = N3.frac (4760452015034108210129493545583274456665915418056209854525872482833484179910392727981314405244387570941113248664132255441) (1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (22971129371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22971129370 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57330867739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57330867738 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11388608997 : Int) * 1 < (0 : Int) * 57330867739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11388608996 rfl
  have hBridge16 : q11EdgeS000G020082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082P08LogY) = N3.frac (11388608997) (57330867739) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11388608997) (57330867739))
  have hInt18 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11388608997 : Int) * (149678185196687355810367331139009800850429431682073320051363583798044474672484499490628458167386450453633900972 : Int) * (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 : Int) = (-1704626326585625834978089613284605275636378876968057056350619812560572735261195599242013175869335461612149775953926245084 : Int) * 57330867739 * 147688228415862410209587010036978386362583318441667234775699274324082658769056925124236697474769994467297571385 := rfl
  have hBridge22 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0) = N3.frac (-1704626326585625834978089613284605275636378876968057056350619812560572735261195599242013175869335461612149775953926245084) (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1704626326585625834978089613284605275636378876968057056350619812560572735261195599242013175869335461612149775953926245084 : Int) * (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 : Int) = (-3409252653171251669956179226569210551272757753936114112701239625121145470522391198484026351738670923224299551907852490168 : Int) * 1 * 8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) = N3.frac (-3409252653171251669956179226569210551272757753936114112701239625121145470522391198484026351738670923224299551907852490168) (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72285418029156993845233552808027866972900749704987020866804279871351849556976726060141856386607772018862369199700642839070035567326612151819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11388608997 : Int) * (4760452015034108210129493545583274456665915418056209854525872482833484179910392727981314405244387570941113248664132255441 : Int) * (72285418029156993845233552808027866972900749704987020866804279871351849556976726060141856386607772018862369199700642839070035567326612151819 : Int) = (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677 : Int) * 57330867739 * 1260846397062013843544443910619454211727237392704327804048489841947058926530801973636282142207883737869100896632787364395521408721 := rfl
  have hBridge32 : ((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) = N3.frac (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677) (72285418029156993845233552808027866972900749704987020866804279871351849556976726060141856386607772018862369199700642839070035567326612151819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (57330867739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11388608997 : Int) * (-11388608997 : Int) * (3286828395706710972121 : Int) = (129700414886549346009 : Int) * 57330867739 * 57330867739 := rfl
  have hBridge37 : (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) = N3.frac (129700414886549346009) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082P08LogY ^ 2) = (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogY) := pow_two q11EdgeS000G020082P08LogY
  have hBridge39 : (q11EdgeS000G020082P08LogY ^ 2) = N3.frac (129700414886549346009) (3286828395706710972121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3286828395706710972121 - (129700414886549346009 : Int) * 1) * (3286828395706710972121 : Int) = (3157127980820161626112 : Int) * 1 * 3286828395706710972121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2)) = N3.frac (3157127980820161626112) (3286828395706710972121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (72285418029156993845233552808027866972900749704987020866804279871351849556976726060141856386607772018862369199700642839070035567326612151819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3286828395706710972121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (69432987789453690897210160173329594467126459833840739234712269034633195495446484161329089697346519362243221716875177728160716550284737773568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3157127980820161626112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677 : Int) * 3286828395706710972121 * (69432987789453690897210160173329594467126459833840739234712269034633195495446484161329089697346519362243221716875177728160716550284737773568 : Int) = (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677 : Int) * 72285418029156993845233552808027866972900749704987020866804279871351849556976726060141856386607772018862369199700642839070035567326612151819 * (3157127980820161626112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))) = N3.frac (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677) (69432987789453690897210160173329594467126459833840739234712269034633195495446484161329089697346519362243221716875177728160716550284737773568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69432987789453690897210160173329594467126459833840739234712269034633195495446484161329089697346519362243221716875177728160716550284737773568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677 : Int) * (34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784 : Int) = (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677 : Int) * 1 * 69432987789453690897210160173329594467126459833840739234712269034633195495446484161329089697346519362243221716875177728160716550284737773568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2)))) = N3.frac (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677) (34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G020082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G020082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G020082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735076139873 : Int) * 34359738368 - (22971129371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G020082P08LogUp - q11EdgeS000G020082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735076139872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22971129371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (735076139872 : Int) = (1 : Int) * 1099511627776 * (22971129371 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082P08LogUp - q11EdgeS000G020082P08LogDown) / q11EdgeS000G020082P08LogDown) = N3.frac (1) (735076139872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3409252653171251669956179226569210551272757753936114112701239625121145470522391198484026351738670923224299551907852490168 : Int) * 34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784 - (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677 : Int) * 8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515) * (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) = (-5381723493378913048904607715813676704478980158292523391225076163569823812206793415580796583934545400940453042604869821372412887151618485064053 : Int) * 8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 * 34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) = N3.frac (-5381723493378913048904607715813676704478980158292523391225076163569823812206793415580796583934545400940453042604869821372412887151618485064053) (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5381723493378913048904607715813676704478980158292523391225076163569823812206793415580796583934545400940453042604869821372412887151618485064053 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840) * (1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 : Int) = (370290551520617200752751045782418305535839981621400032695801999440674589876203562351284589827378477878990052022494776886228517869978109125660460332422159003 : Int) * 13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) + ((q11EdgeS000G020082P08LogK : Rat) * L2.lo)) = N3.frac (370290551520617200752751045782418305535839981621400032695801999440674589876203562351284589827378477878990052022494776886228517869978109125660460332422159003) (1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3409252653171251669956179226569210551272757753936114112701239625121145470522391198484026351738670923224299551907852490168 : Int) * 34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784 + (54214926648204224023752316728283109089905730953315967800973412527272145984184665275691370883451936274174938100932234835513274802677 : Int) * 8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515) * (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) = (-5381723451633419529787355217524392823700986159065110557171780956820296166207241007758604321652189820682462111490167483654592063806396887002763 : Int) * 8467094289917029329347596142242473367754905527946943823575476427512261532392271120059640246256193842250398825829346048515 * 34716493894726845448605080086664797233563229916920369617356134517316597747723242080664544848673259681121610858437588864080358275142368886784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) = N3.frac (-5381723451633419529787355217524392823700986159065110557171780956820296166207241007758604321652189820682462111490167483654592063806396887002763) (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735076139872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5381723451633419529787355217524392823700986159065110557171780956820296166207241007758604321652189820682462111490167483654592063806396887002763 : Int) * 735076139872 + (1 : Int) * 13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840) * (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) = (-5381723451615236583253684225762882454477412565456781407078730087947593233685348968798292497100279098468864241995216460654645143128677509820043 : Int) * 13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 * 735076139872 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) + ((q11EdgeS000G020082P08LogUp - q11EdgeS000G020082P08LogDown) / q11EdgeS000G020082P08LogDown)) = N3.frac (-5381723451615236583253684225762882454477412565456781407078730087947593233685348968798292497100279098468864241995216460654645143128677509820043) (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5381723451615236583253684225762882454477412565456781407078730087947593233685348968798292497100279098468864241995216460654645143128677509820043 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840) * (1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 : Int) = (370290555503511761153169264414187875457264899669219926635894841460732737385218317464091956862971486938194597079447498071435843252538786363808285376665953637 : Int) * 13365850149469835497712955833365946934921843518014342302682111789166890132873448201055849766739204977231820180498471712670937935929812021411840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) + ((q11EdgeS000G020082P08LogUp - q11EdgeS000G020082P08LogDown) / q11EdgeS000G020082P08LogDown)) + ((q11EdgeS000G020082P08LogK : Rat) * L2.hi)) = N3.frac (370290555503511761153169264414187875457264899669219926635894841460732737385218317464091956862971486938194597079447498071435843252538786363808285376665953637) (1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319407995022 : Int) * 1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 ≤ (370290551520617200752751045782418305535839981621400032695801999440674589876203562351284589827378477878990052022494776886228517869978109125660460332422159003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174764893078373766484109287287735900541911501089291046935770493675732638104419770476545039778754932303836417968733962244486643733868423182966114200823267328 rfl
  have hInt115 : (370290551520617200752751045782418305535839981621400032695801999440674589876203562351284589827378477878990052022494776886228517869978109125660460332422159003 : Int) * 1099511627776 < ((319407995022 : Int)+1) * 1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099901907370028208929495051679200872273968656192045003353584954967655169062008623941775593798516050174478952638496387550944296506019960817033885799176732671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) + ((q11EdgeS000G020082P08LogK : Rat) * L2.lo))) = N3.frac (319407995022) 1099511627776 := root129_rdn_cert (319407995022 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319407998458 : Int)-1) * 1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 < (370290555503511761153169264414187875457264899669219926635894841460732737385218317464091956862971486938194597079447498071435843252538786363808285376665953637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933186718857374139736416307509281338119423033847117261039950213446548049507731577974721821984833810598159478752468718357779072922136500893519971217217421311 rfl
  have hInt119 : (370290555503511761153169264414187875457264899669219926635894841460732737385218317464091956862971486938194597079447498071435843252538786363808285376665953637 : Int) * 1099511627776 ≤ (319407998458 : Int) * 1274666800448401975413604338966936772815880157281336050289355448643387807166428394418320633577270982478315370607230349795430940239888384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341480081591027835677188031457655434696457123434218789249405235196839757658696816443598811592437171880155891854761631437651867317751883106480028782782578688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) + ((q11EdgeS000G020082P08LogUp - q11EdgeS000G020082P08LogDown) / q11EdgeS000G020082P08LogDown)) + ((q11EdgeS000G020082P08LogK : Rat) * L2.hi))) = N3.frac (319407998458) 1099511627776 := root129_rup_cert (319407998458 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082P08LogPositive.lo = N3.frac (159703997511) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G020082P08LogPositive.hi = N3.frac (159703999229) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319407995022 : Int) * 549755813888 = (159703997511 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) + ((q11EdgeS000G020082P08LogK : Rat) * L2.lo))) = q11EdgeS000G020082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319407998458 : Int) * 549755813888 = (159703999229 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082P08LogY * q11EdgeS000G020082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P08LogY) * q11EdgeS000G020082P08LogP6) / ((1 : Rat) - (q11EdgeS000G020082P08LogY ^ 2))))) + ((q11EdgeS000G020082P08LogUp - q11EdgeS000G020082P08LogDown) / q11EdgeS000G020082P08LogDown)) + ((q11EdgeS000G020082P08LogK : Rat) * L2.hi))) = q11EdgeS000G020082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082P08LogValue : QI := ⟨((159703997511 : Rat) / 549755813888), ((159703999229 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082P08LogValue_exact : logI q11EdgeS000G020082P08LogArgument = q11EdgeS000G020082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P08LogArgument q11EdgeS000G020082P08LogK q11EdgeS000G020082P08LogPositive q11EdgeS000G020082P08LogValue q11EdgeS000G020082P08LogK_exact q11EdgeS000G020082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P08LogArgument = N3.frac (33443925490138574445380956325271227375475601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (33443925490138574445380956325271227375475601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33443925490138574445380956325271227375475600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P08LogPositive.lo = N3.frac (159703997511) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G020082P08LogPositive.hi = N3.frac (159703999229) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G020082P08LogValue.lo = N3.frac (159703997511) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G020082P08LogValue.hi = N3.frac (159703999229) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159703997511 : Int) * 549755813888 = (159703997511 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G020082P08LogPositive.lo = q11EdgeS000G020082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159703999229 : Int) * 549755813888 = (159703999229 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G020082P08LogPositive.hi = q11EdgeS000G020082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P08AtanMagnitude : Rat := ((5780268911641010682199 : Rat) / 180046658550000000000)
def q11EdgeS000G020082P08AtanReduced : Rat := ((180046658550000000000 : Rat) / 5780268911641010682199)
def q11EdgeS000G020082P08AtanRatio : Rat := ((180046658550000000000 : Rat) / 5780268911641010682199)
def q11EdgeS000G020082P08AtanDown : Rat := ((17124064437 : Rat) / 549755813888)
def q11EdgeS000G020082P08AtanUp : Rat := ((34248128875 : Rat) / 1099511627776)
def q11EdgeS000G020082P08AtanIndex : Nat := 0
theorem q11EdgeS000G020082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P08AtanArgument = q11EdgeS000G020082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P08AtanArgument = N3.frac (5780268911641010682199) (180046658550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (0 : Int) * 180046658550000000000 ≤ (5780268911641010682199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5780268911641010682199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P08AtanMagnitude = N3.frac (5780268911641010682199) (180046658550000000000) := rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5780268911641010682199 : Int) * 180046658550000000000 = (5780268911641010682199 : Int) * 180046658550000000000 := rfl
  have hBridge11 : q11EdgeS000G020082P08AtanArgument = q11EdgeS000G020082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P08AtanMagnitude = q11EdgeS000G020082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P08AtanMagnitude = N3.frac (5780268911641010682199) (180046658550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (1 : Int) * 180046658550000000000 < (5780268911641010682199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5600222253091010682198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 180046658550000000000 * (5780268911641010682199 : Int) = (180046658550000000000 : Int) * 1 * (5780268911641010682199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P08AtanMagnitude) = N3.frac (180046658550000000000) (5780268911641010682199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P08AtanReduced = N3.frac (180046658550000000000) (5780268911641010682199) := rfl
  have hInt14 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (180046658550000000000 : Int) * 5780268911641010682199 = (180046658550000000000 : Int) * 5780268911641010682199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P08AtanMagnitude) = q11EdgeS000G020082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P08AtanIndex_exact : atIdx q11EdgeS000G020082P08AtanReduced = q11EdgeS000G020082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P08AtanReduced = N3.frac (180046658550000000000) (5780268911641010682199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5780268911641010682199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5780268911641010682198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (180046658550000000000 : Int) * 8 < (1 : Int) * 5780268911641010682199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4339895643241010682198 rfl
  have hBridge13 : q11EdgeS000G020082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P08AtanIndex]
theorem q11EdgeS000G020082P08AtanRatio_exact : (q11EdgeS000G020082P08AtanReduced - (q11EdgeS000G020082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P08AtanReduced * ((q11EdgeS000G020082P08AtanIndex : Rat) / 4)) = q11EdgeS000G020082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P08AtanReduced = N3.frac (180046658550000000000) (5780268911641010682199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((180046658550000000000 : Int) * 1 - (0 : Int) * 5780268911641010682199) * (5780268911641010682199 : Int) = (180046658550000000000 : Int) * 5780268911641010682199 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P08AtanReduced - ((q11EdgeS000G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (180046658550000000000) (5780268911641010682199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180046658550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5780268911641010682199 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P08AtanReduced * ((q11EdgeS000G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P08AtanReduced * ((q11EdgeS000G020082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180046658550000000000 : Int) * 1 * (5780268911641010682199 : Int) = (180046658550000000000 : Int) * 5780268911641010682199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P08AtanReduced - ((q11EdgeS000G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P08AtanReduced * ((q11EdgeS000G020082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180046658550000000000) (5780268911641010682199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P08AtanRatio = N3.frac (180046658550000000000) (5780268911641010682199) := rfl
  have hInt35 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5780268911641010682199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180046658550000000000 : Int) * 5780268911641010682199 = (180046658550000000000 : Int) * 5780268911641010682199 := rfl
  have hBridge38 : ((q11EdgeS000G020082P08AtanReduced - ((q11EdgeS000G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P08AtanReduced * ((q11EdgeS000G020082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P08AtanDown_exact : rdn q11EdgeS000G020082P08AtanRatio = q11EdgeS000G020082P08AtanDown := by
  have hBridge1 : q11EdgeS000G020082P08AtanRatio = N3.frac (180046658550000000000) (5780268911641010682199) := rfl
  have hInt2 : 0 < (5780268911641010682199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34248128874 : Int) * 5780268911641010682199 ≤ (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5683115217237990286074 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 < ((34248128874 : Int)+1) * 5780268911641010682199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97153694403020396124 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P08AtanRatio) = N3.frac (34248128874) 1099511627776 := root129_rdn_cert (34248128874 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34248128874 : Int) * 549755813888 = (17124064437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P08AtanRatio) = q11EdgeS000G020082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P08AtanUp_exact : rup q11EdgeS000G020082P08AtanRatio = q11EdgeS000G020082P08AtanUp := by
  have hBridge1 : q11EdgeS000G020082P08AtanRatio = N3.frac (180046658550000000000) (5780268911641010682199) := rfl
  have hInt2 : 0 < (5780268911641010682199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34248128875 : Int)-1) * 5780268911641010682199 < (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5683115217237990286073 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 ≤ (34248128875 : Int) * 5780268911641010682199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97153694403020396125 rfl
  have hBridge5 : (rup q11EdgeS000G020082P08AtanRatio) = N3.frac (34248128875) 1099511627776 := root129_rup_cert (34248128875 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P08AtanUp = N3.frac (34248128875) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34248128875 : Int) * 1099511627776 = (34248128875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P08AtanRatio) = q11EdgeS000G020082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P08AtanH0 : Rat := ((970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G020082P08AtanH1 : Rat := ((3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G020082P08AtanH2 : Rat := ((2124265805943124890643692077895179364623385650768366071220907279857227493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G020082P08AtanH3 : Rat := ((1004024746482932122548486502105188766567395971415 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G020082P08AtanH4 : Rat := ((3321906901694647477299263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G020082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P08AtanP1 : Rat := ((293233582842528126969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G020082P08AtanP2 : Rat := ((85985934106665805923594990649891385126961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G020082P08AtanP3 : Rat := ((25213963532159152356461573147969511366924355558609475593111209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G020082P08AtanP4 : Rat := ((7393580864195873907783689970834387693694882600985599654412199513019945278089095521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G020082P08AtanP5 : Rat := ((2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G020082P08AtanP6 : Rat := ((635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G020082P08AtanH6_exact : hsum (-q11EdgeS000G020082P08AtanDown ^ 2) 6 0 = q11EdgeS000G020082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge8 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (-293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P08AtanH5_exact : hsum (-q11EdgeS000G020082P08AtanDown ^ 2) 5 1 = q11EdgeS000G020082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge8 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (-293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-293233582842528126969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH6)) = q11EdgeS000G020082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P08AtanDown ^ 2) 5 0 q11EdgeS000G020082P08AtanH6 q11EdgeS000G020082P08AtanH5 q11EdgeS000G020082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9d51131825cd18a6 : q11EdgeS000G020082P08AtanH4 = N3.frac (3321906901694647477299263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanH4_exact : hsum (-q11EdgeS000G020082P08AtanDown ^ 2) 4 2 = q11EdgeS000G020082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge8 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (-293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P08AtanH4 = N3.frac (3321906901694647477299263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d51131825cd18a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-293233582842528126969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-293233582842528126969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH5) = N3.frac (-293233582842528126969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-293233582842528126969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321906901694647477299263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH5)) = N3.frac (3321906901694647477299263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321906901694647477299263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321906901694647477299263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH5)) = q11EdgeS000G020082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P08AtanDown ^ 2) 4 1 q11EdgeS000G020082P08AtanH5 q11EdgeS000G020082P08AtanH4 q11EdgeS000G020082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_52be3f5815712529 : q11EdgeS000G020082P08AtanH3 = N3.frac (1004024746482932122548486502105188766567395971415) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanH3_exact : hsum (-q11EdgeS000G020082P08AtanDown ^ 2) 3 3 = q11EdgeS000G020082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge8 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (-293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P08AtanH3 = N3.frac (1004024746482932122548486502105188766567395971415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_52be3f5815712529
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P08AtanH4 = N3.frac (3321906901694647477299263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d51131825cd18a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-293233582842528126969 : Int) * (3321906901694647477299263 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-108232740294804816649545769607972778008235983 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH4) = N3.frac (-108232740294804816649545769607972778008235983) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-108232740294804816649545769607972778008235983 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004024746482932122548486502105188766567395971415 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH4)) = N3.frac (1004024746482932122548486502105188766567395971415) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004024746482932122548486502105188766567395971415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004024746482932122548486502105188766567395971415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH4)) = q11EdgeS000G020082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P08AtanDown ^ 2) 3 2 q11EdgeS000G020082P08AtanH4 q11EdgeS000G020082P08AtanH3 q11EdgeS000G020082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ca2deeeb6732a4f : q11EdgeS000G020082P08AtanH2 = N3.frac (2124265805943124890643692077895179364623385650768366071220907279857227493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanH2_exact : hsum (-q11EdgeS000G020082P08AtanDown ^ 2) 2 4 = q11EdgeS000G020082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge8 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (-293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P08AtanH2 = N3.frac (2124265805943124890643692077895179364623385650768366071220907279857227493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8ca2deeeb6732a4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P08AtanH3 = N3.frac (1004024746482932122548486502105188766567395971415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_52be3f5815712529
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-293233582842528126969 : Int) * (1004024746482932122548486502105188766567395971415 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-294413773673751177242545537228894946311182532022597553830036214591135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH3) = N3.frac (-294413773673751177242545537228894946311182532022597553830036214591135) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-294413773673751177242545537228894946311182532022597553830036214591135 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124265805943124890643692077895179364623385650768366071220907279857227493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH3)) = N3.frac (2124265805943124890643692077895179364623385650768366071220907279857227493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124265805943124890643692077895179364623385650768366071220907279857227493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124265805943124890643692077895179364623385650768366071220907279857227493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH3)) = q11EdgeS000G020082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P08AtanDown ^ 2) 2 3 q11EdgeS000G020082P08AtanH3 q11EdgeS000G020082P08AtanH2 q11EdgeS000G020082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8724077a9d9cc69b : q11EdgeS000G020082P08AtanH1 = N3.frac (3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanH1_exact : hsum (-q11EdgeS000G020082P08AtanDown ^ 2) 1 5 = q11EdgeS000G020082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge8 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (-293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P08AtanH1 = N3.frac (3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8724077a9d9cc69b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P08AtanH2 = N3.frac (2124265805943124890643692077895179364623385650768366071220907279857227493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8ca2deeeb6732a4f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-293233582842528126969 : Int) * (2124265805943124890643692077895179364623385650768366071220907279857227493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-622906073186573090622362356363099304764808573332649647788596376624691531892196507414621558717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH2) = N3.frac (-622906073186573090622362356363099304764808573332649647788596376624691531892196507414621558717) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-622906073186573090622362356363099304764808573332649647788596376624691531892196507414621558717 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH2)) = N3.frac (3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH2)) = q11EdgeS000G020082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P08AtanDown ^ 2) 1 4 q11EdgeS000G020082P08AtanH2 q11EdgeS000G020082P08AtanH1 q11EdgeS000G020082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b159dcba5bcb7e95 : q11EdgeS000G020082P08AtanH0 = N3.frac (970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanH0_exact : hsum (-q11EdgeS000G020082P08AtanDown ^ 2) 0 6 = q11EdgeS000G020082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge8 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (-293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P08AtanH0 = N3.frac (970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b159dcba5bcb7e95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P08AtanH1 = N3.frac (3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8724077a9d9cc69b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-293233582842528126969 : Int) * (3210455535020871459330021025724963686937429172355436880859802253884011059879114862660726461380809 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-313804459696931890473101000153359174392010262194004275411384387957531591621529927274758006597343610117288773403979307 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH1) = N3.frac (-313804459696931890473101000153359174392010262194004275411384387957531591621529927274758006597343610117288773403979307) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-313804459696931890473101000153359174392010262194004275411384387957531591621529927274758006597343610117288773403979307 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH1)) = N3.frac (970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P08AtanDown ^ 2)) * q11EdgeS000G020082P08AtanH1)) = q11EdgeS000G020082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P08AtanDown ^ 2) 0 5 q11EdgeS000G020082P08AtanH1 q11EdgeS000G020082P08AtanH0 q11EdgeS000G020082P08AtanH1_exact hBridge33
theorem q11EdgeS000G020082P08AtanP0_exact : (q11EdgeS000G020082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b99381769a95fc5 : q11EdgeS000G020082P08AtanP1 = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanP1_exact : (q11EdgeS000G020082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P08AtanP1 = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b99381769a95fc5
  have hBridge2 : q11EdgeS000G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge10 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (293233582842528126969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P08AtanP0 * (q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293233582842528126969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (293233582842528126969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P08AtanP0 * (q11EdgeS000G020082P08AtanDown ^ 2)) = q11EdgeS000G020082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08AtanDown ^ 2) 0 q11EdgeS000G020082P08AtanP0 q11EdgeS000G020082P08AtanP1 q11EdgeS000G020082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6abd652616dc1535 : q11EdgeS000G020082P08AtanP2 = N3.frac (85985934106665805923594990649891385126961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanP2_exact : (q11EdgeS000G020082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P08AtanP2 = N3.frac (85985934106665805923594990649891385126961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6abd652616dc1535
  have hBridge2 : q11EdgeS000G020082P08AtanP1 = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b99381769a95fc5
  have hBridge3 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge10 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293233582842528126969 : Int) * (293233582842528126969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (85985934106665805923594990649891385126961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P08AtanP1 * (q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (85985934106665805923594990649891385126961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85985934106665805923594990649891385126961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (85985934106665805923594990649891385126961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P08AtanP1 * (q11EdgeS000G020082P08AtanDown ^ 2)) = q11EdgeS000G020082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08AtanDown ^ 2) 1 q11EdgeS000G020082P08AtanP1 q11EdgeS000G020082P08AtanP2 q11EdgeS000G020082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3dd9d3262746f2e1 : q11EdgeS000G020082P08AtanP3 = N3.frac (25213963532159152356461573147969511366924355558609475593111209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanP3_exact : (q11EdgeS000G020082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P08AtanP3 = N3.frac (25213963532159152356461573147969511366924355558609475593111209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3dd9d3262746f2e1
  have hBridge2 : q11EdgeS000G020082P08AtanP2 = N3.frac (85985934106665805923594990649891385126961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6abd652616dc1535
  have hBridge3 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge10 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85985934106665805923594990649891385126961 : Int) * (293233582842528126969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (25213963532159152356461573147969511366924355558609475593111209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P08AtanP2 * (q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (25213963532159152356461573147969511366924355558609475593111209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25213963532159152356461573147969511366924355558609475593111209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (25213963532159152356461573147969511366924355558609475593111209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P08AtanP2 * (q11EdgeS000G020082P08AtanDown ^ 2)) = q11EdgeS000G020082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08AtanDown ^ 2) 2 q11EdgeS000G020082P08AtanP2 q11EdgeS000G020082P08AtanP3 q11EdgeS000G020082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b98c465613c406c : q11EdgeS000G020082P08AtanP4 = N3.frac (7393580864195873907783689970834387693694882600985599654412199513019945278089095521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanP4_exact : (q11EdgeS000G020082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P08AtanP4 = N3.frac (7393580864195873907783689970834387693694882600985599654412199513019945278089095521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b98c465613c406c
  have hBridge2 : q11EdgeS000G020082P08AtanP3 = N3.frac (25213963532159152356461573147969511366924355558609475593111209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3dd9d3262746f2e1
  have hBridge3 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge10 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25213963532159152356461573147969511366924355558609475593111209 : Int) * (293233582842528126969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7393580864195873907783689970834387693694882600985599654412199513019945278089095521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P08AtanP3 * (q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (7393580864195873907783689970834387693694882600985599654412199513019945278089095521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7393580864195873907783689970834387693694882600985599654412199513019945278089095521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7393580864195873907783689970834387693694882600985599654412199513019945278089095521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P08AtanP3 * (q11EdgeS000G020082P08AtanDown ^ 2)) = q11EdgeS000G020082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08AtanDown ^ 2) 3 q11EdgeS000G020082P08AtanP3 q11EdgeS000G020082P08AtanP4 q11EdgeS000G020082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_560bdf2235cfffc4 : q11EdgeS000G020082P08AtanP5 = N3.frac (2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanP5_exact : (q11EdgeS000G020082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P08AtanP5 = N3.frac (2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_560bdf2235cfffc4
  have hBridge2 : q11EdgeS000G020082P08AtanP4 = N3.frac (7393580864195873907783689970834387693694882600985599654412199513019945278089095521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b98c465613c406c
  have hBridge3 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge10 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7393580864195873907783689970834387693694882600985599654412199513019945278089095521 : Int) * (293233582842528126969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P08AtanP4 * (q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P08AtanP4 * (q11EdgeS000G020082P08AtanDown ^ 2)) = q11EdgeS000G020082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08AtanDown ^ 2) 4 q11EdgeS000G020082P08AtanP4 q11EdgeS000G020082P08AtanP5 q11EdgeS000G020082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_25797c08a302169e : q11EdgeS000G020082P08AtanP6 = N3.frac (635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanP6_exact : (q11EdgeS000G020082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P08AtanP6 = N3.frac (635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_25797c08a302169e
  have hBridge2 : q11EdgeS000G020082P08AtanP5 = N3.frac (2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_560bdf2235cfffc4
  have hBridge3 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17124064437 : Int) * (17124064437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (293233582842528126969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P08AtanDown ^ 2) = (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanDown) := pow_two q11EdgeS000G020082P08AtanDown
  have hBridge10 : (q11EdgeS000G020082P08AtanDown ^ 2) = N3.frac (293233582842528126969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2168046206844111492704539089188333973333356141821217245869995637874698343706280018650267706811457205849 : Int) * (293233582842528126969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P08AtanP5 * (q11EdgeS000G020082P08AtanDown ^ 2)) = N3.frac (635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P08AtanP5 * (q11EdgeS000G020082P08AtanDown ^ 2)) = q11EdgeS000G020082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P08AtanDown ^ 2) 5 q11EdgeS000G020082P08AtanP5 q11EdgeS000G020082P08AtanP6 q11EdgeS000G020082P08AtanP5_exact hBridge19
def q11EdgeS000G020082P08AtanSeries : QI := ⟨((65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Rat) / (5005 * 2 ^ 507)), ((65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G020082P08AtanShifted : QI := ⟨((65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Rat) / (5005 * 2 ^ 507)), ((65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G020082P08AtanPositive : QI := ⟨((61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719 : Rat) / (95462799072265625 * 2 ^ 507)), ((61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G020082P08AtanValue : QI := ⟨((1692871767031 : Rat) / 1099511627776), ((1692871767033 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9b9924fa688b7e7c : q11EdgeS000G020082P08AtanSeries.lo = N3.frac (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcac7f01d902cf8b : q11EdgeS000G020082P08AtanSeries.hi = N3.frac (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanSeries_exact : atser q11EdgeS000G020082P08AtanRatio = q11EdgeS000G020082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P08AtanRatio q11EdgeS000G020082P08AtanDown q11EdgeS000G020082P08AtanUp q11EdgeS000G020082P08AtanH0 q11EdgeS000G020082P08AtanP6 q11EdgeS000G020082P08AtanSeries
    q11EdgeS000G020082P08AtanDown_exact q11EdgeS000G020082P08AtanUp_exact q11EdgeS000G020082P08AtanH0_exact q11EdgeS000G020082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P08AtanDown = N3.frac (17124064437) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082P08AtanUp = N3.frac (34248128875) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P08AtanH0 = N3.frac (970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b159dcba5bcb7e95
  have hBridge7 : q11EdgeS000G020082P08AtanP6 = N3.frac (635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_25797c08a302169e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17124064437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17124064437 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (17124064437 : Int) * (970551628219463035900082447067385284982772765362074601622834565092657052858069739537972762513766977779358024907755966933 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (16619788621065352604292656117194547301150609268988847114190523863237530248684101235288052193636643827096473987013464158831933261721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanH0) = N3.frac (16619788621065352604292656117194547301150609268988847114190523863237530248684101235288052193636643827096473987013464158831933261721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17124064437 : Int) * (635743957001051638447733269297074670551124762586117680225876021844860838149229637202583498523289833601097503991456241441681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10886520485119365533543411160031780354118006737351005917852861712844616609765236129367172251585709455812201412269561375913175221598597 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanP6) = N3.frac (10886520485119365533543411160031780354118006737351005917852861712844616609765236129367172251585709455812201412269561375913175221598597) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10886520485119365533543411160031780354118006737351005917852861712844616609765236129367172251585709455812201412269561375913175221598597 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10886520485119365533543411160031780354118006737351005917852861712844616609765236129367172251585709455812201412269561375913175221598597 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanP6) / (13 : Rat)) = N3.frac (10886520485119365533543411160031780354118006737351005917852861712844616609765236129367172251585709455812201412269561375913175221598597) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16619788621065352604292656117194547301150609268988847114190523863237530248684101235288052193636643827096473987013464158831933261721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10886520485119365533543411160031780354118006737351005917852861712844616609765236129367172251585709455812201412269561375913175221598597 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanH0) - ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanP6) / (13 : Rat))) = N3.frac (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16619788621065352604292656117194547301150609268988847114190523863237530248684101235288052193636643827096473987013464158831933261721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10886520485119365533543411160031780354118006737351005917852861712844616609765236129367172251585709455812201412269561375913175221598597 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (65299297636765786798471828267816403689007351369896409452829518336411620578812012800562755184591838046596334230629132040408899204999597308579833352635498757 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanH0) + ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanP6) / (13 : Rat))) = N3.frac (65299297636765786798471828267816403689007351369896409452829518336411620578812012800562755184591838046596334230629132040408899204999597308579833352635498757) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34248128875 : Int) * 549755813888 - (17124064437 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G020082P08AtanUp - q11EdgeS000G020082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((65299297636765786798471828267816403689007351369896409452829518336411620578812012800562755184591838046596334230629132040408899204999597308579833352635498757 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanH0) + ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P08AtanUp - q11EdgeS000G020082P08AtanDown)) = N3.frac (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P08AtanSeries.lo = N3.frac (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b9924fa688b7e7c
  have hBridge52 : q11EdgeS000G020082P08AtanSeries.hi = N3.frac (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcac7f01d902cf8b
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanH0) - ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanP6) / (13 : Rat))) = q11EdgeS000G020082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanH0) + ((q11EdgeS000G020082P08AtanDown * q11EdgeS000G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P08AtanUp - q11EdgeS000G020082P08AtanDown)) = q11EdgeS000G020082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_09ff8e7ad4cf43b8 : q11EdgeS000G020082P08AtanShifted.lo = N3.frac (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b82e839868a80554 : q11EdgeS000G020082P08AtanShifted.hi = N3.frac (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanShifted_exact : atanS q11EdgeS000G020082P08AtanReduced = q11EdgeS000G020082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P08AtanReduced q11EdgeS000G020082P08AtanRatio q11EdgeS000G020082P08AtanIndex q11EdgeS000G020082P08AtanSeries q11EdgeS000G020082P08AtanShifted
    q11EdgeS000G020082P08AtanIndex_exact q11EdgeS000G020082P08AtanRatio_exact q11EdgeS000G020082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P08AtanSeries.lo = N3.frac (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b9924fa688b7e7c
  have hBridge5 : q11EdgeS000G020082P08AtanSeries.hi = N3.frac (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcac7f01d902cf8b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P08AtanSeries.lo) = N3.frac (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P08AtanSeries.hi) = N3.frac (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P08AtanShifted.lo = N3.frac (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09ff8e7ad4cf43b8
  have hBridge17 : q11EdgeS000G020082P08AtanShifted.hi = N3.frac (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b82e839868a80554
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P08AtanSeries.lo) = q11EdgeS000G020082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P08AtanSeries.hi) = q11EdgeS000G020082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5df13b0f6dafd22d : q11EdgeS000G020082P08AtanPositive.lo = N3.frac (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bed36b366433e05 : q11EdgeS000G020082P08AtanPositive.hi = N3.frac (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P08AtanPositive_exact : atanP q11EdgeS000G020082P08AtanMagnitude = q11EdgeS000G020082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P08AtanMagnitude q11EdgeS000G020082P08AtanReduced q11EdgeS000G020082P08AtanShifted q11EdgeS000G020082P08AtanPositive
    q11EdgeS000G020082P08AtanReduced_exact q11EdgeS000G020082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P08AtanMagnitude = N3.frac (5780268911641010682199) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (1 : Int) * 180046658550000000000 < (5780268911641010682199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5600222253091010682198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P08AtanShifted.lo = N3.frac (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09ff8e7ad4cf43b8
  have hBridge24 : q11EdgeS000G020082P08AtanShifted.hi = N3.frac (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b82e839868a80554
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (65299297638673056267994721470705184711360231907038955070998241555411874556219847951050173022568172524847405680294040950353069144891164339619242272063963397 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P08AtanShifted.hi) = N3.frac (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (65299297636765786790089207494274492228178924776671938580158653148651346022065309281672400395072606226983611596908135759433504117552035049126688432004579067 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P08AtanShifted.lo) = N3.frac (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P08AtanPositive.lo = N3.frac (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5df13b0f6dafd22d
  have hBridge46 : q11EdgeS000G020082P08AtanPositive.hi = N3.frac (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bed36b366433e05
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P08AtanShifted.hi) = q11EdgeS000G020082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P08AtanShifted.lo) = q11EdgeS000G020082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P08AtanValue_exact : atanI q11EdgeS000G020082P08AtanArgument = q11EdgeS000G020082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P08AtanArgument q11EdgeS000G020082P08AtanMagnitude q11EdgeS000G020082P08AtanPositive q11EdgeS000G020082P08AtanValue
    q11EdgeS000G020082P08AtanMagnitude_exact q11EdgeS000G020082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P08AtanArgument = N3.frac (5780268911641010682199) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (0 : Int) * 180046658550000000000 ≤ (5780268911641010682199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5780268911641010682199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P08AtanPositive.lo = N3.frac (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5df13b0f6dafd22d
  have hBridge10 : q11EdgeS000G020082P08AtanPositive.hi = N3.frac (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bed36b366433e05
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1692871767031 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4414765978477262556760008665561560200455918230932136377398041569400413254602096233654397779365332707980884742689803947736353504422433161396362926208691749133473697234944 rfl
  have hInt13 : (61583760015024351679385391554157179435025176821114254842243993979861456736141712366272744191175550370066578517817615068842391487724381771224381441930244144716603379264719 : Int) * 1099511627776 < ((1692871767031 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35583573847011482705486120320332321041839720051405605984330164722887549760547796703823060257966577220095745760382554830098442318361151780576071840844108250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P08AtanPositive.lo) = N3.frac (1692871767031) 1099511627776 := root129_rdn_cert (1692871767031 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1692871767033 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4414766374166760410813366094854371464969961162141190614006753515428494559712868759746476930599768085181144974123676978536569224434342446913031358041863023354471207927807 rfl
  have hInt17 : (61583760015060729957896264180874625077900992334100346114506947475051994640267448938150477582062601376995325405847175947350106431685268339483606878259650204382825416381233 : Int) * 1099511627776 ≤ (1692871767033 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35583573451321984851432762891039509777325677120196551747721452776859468455437024177730981106732141842895485528948681799298226598349242495059403409010936976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G020082P08AtanPositive.hi) = N3.frac (1692871767033) 1099511627776 := root129_rup_cert (1692871767033 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P08AtanValue.lo = N3.frac (1692871767031) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082P08AtanValue.hi = N3.frac (1692871767033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692871767031 : Int) * 1099511627776 = (1692871767031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P08AtanPositive.lo) = q11EdgeS000G020082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692871767033 : Int) * 1099511627776 = (1692871767033 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P08AtanPositive.hi) = q11EdgeS000G020082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P08 : EV := ⟨⟨((-1025255476869 : Rat) / 1099511627776), ((-512627737441 : Rat) / 549755813888)⟩, ⟨((159703997511 : Rat) / 1099511627776), ((159703999229 : Rat) / 1099511627776)⟩, ⟨((1692871767031 : Rat) / 1099511627776), ((1692871767033 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082P08AtU_exact : edge q11EdgeS000G020082P08U q11EdgeS000G020082Y = q11EdgeS000G020082P08 := by
  refine q11Edge082_exact q11EdgeS000G020082P08U q11EdgeS000G020082Y q11EdgeS000G020082P08LogArgument q11EdgeS000G020082P08AtanArgument q11EdgeS000G020082P08LogValue q11EdgeS000G020082P08AtanValue q11EdgeS000G020082P08
    q11EdgeS000G020082P08LogArgument_exact q11EdgeS000G020082P08AtanArgument_exact q11EdgeS000G020082P08LogValue_exact q11EdgeS000G020082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P08U = N3.frac (5780268911641010682199) (5001236315068554005000) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (5001236315068554005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001236315068554004999 rfl
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (5780268911641010682199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5780268911641010682199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P08LogValue.lo = N3.frac (159703997511) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G020082P08LogValue.hi = N3.frac (159703999229) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159703997511 : Int) * (1099511627776 : Int) = (159703997511 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.lo) = N3.frac (159703997511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159703999229 : Int) * (1099511627776 : Int) = (159703999229 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.hi) = N3.frac (159703999229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P08AtanValue.lo = N3.frac (1692871767031) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082P08AtanValue.hi = N3.frac (1692871767033) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159703997511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939807630265 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939807630265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5780268911641010682199 : Int) * (-939807630265 : Int) * (1099783496334693962213622808576000 : Int) = (-1086468165628757784325398641830547 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1086468165628757784325398641830547) (1099783496334693962213622808576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1692871767031 : Int) * (8592058565114796579793928192 : Int) = (476243601574321256664140625 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P08AtanValue.lo) = N3.frac (476243601574321256664140625) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1086468165628757784325398641830547 : Int) * 8592058565114796579793928192 + (476243601574321256664140625 : Int) * 1099783496334693962213622808576000) * (1099783496334693962213622808576000 : Int) = (-1025508984627244663472388641830547 : Int) * 1099783496334693962213622808576000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P08AtanValue.lo)) = N3.frac (-1025508984627244663472388641830547) (1099783496334693962213622808576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159703999229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939807628547 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.hi) - (1 : Rat)) = N3.frac (-939807628547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5780268911641010682199 : Int) * (-939807628547 : Int) * (5498917481673469811068114042880000 : Int) = (-5432340818213286931427736857134853 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5432340818213286931427736857134853) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1692871767033 : Int) * (8592058565114796579793928192 : Int) = (476243601574883902472109375 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P08AtanValue.hi) = N3.frac (476243601574883902472109375) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5432340818213286931427736857134853 : Int) * 8592058565114796579793928192 + (476243601574883902472109375 : Int) * 5498917481673469811068114042880000) * (5498917481673469811068114042880000 : Int) = (-5127544913205361233845586857134853 : Int) * 5498917481673469811068114042880000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P08AtanValue.hi)) = N3.frac (-5127544913205361233845586857134853) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1099783496334693962213622808576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1025255476869 : Int) * 1099783496334693962213622808576000 ≤ (-1025508984627244663472388641830547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 868031326167555444683406498070528 rfl
  have hInt80 : (-1025508984627244663472388641830547 : Int) * 1099511627776 < ((-1025255476869 : Int)+1) * 1099783496334693962213622808576000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231752170167138517530216310505471 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P08AtanValue.lo))) = N3.frac (-1025255476869) 1099511627776 := root129_rdn_cert (-1025255476869 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498917481673469811068114042880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1025255474882 : Int)-1) * 5498917481673469811068114042880000 < (-5127544913205361233845586857134853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2588372693354562969801243410563071 rfl
  have hInt84 : (-5127544913205361233845586857134853 : Int) * 1099511627776 ≤ (-1025255474882 : Int) * 5498917481673469811068114042880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2910544788318906841266870632316928 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P08AtanValue.hi))) = N3.frac (-1025255474882) 1099511627776 := root129_rup_cert (-1025255474882 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P08.g.lo = N3.frac (-1025255476869) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1025255476869 : Int) * 1099511627776 = (-1025255476869 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P08AtanValue.lo))) = q11EdgeS000G020082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P08.g.hi = N3.frac (-512627737441) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1025255474882 : Int) * 549755813888 = (-512627737441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P08AtanValue.hi))) = q11EdgeS000G020082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P08.l.lo = N3.frac (159703997511) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159703997511 : Int) * 1099511627776 = (159703997511 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.lo) = q11EdgeS000G020082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P08.l.hi = N3.frac (159703999229) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159703999229 : Int) * 1099511627776 = (159703999229 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P08LogValue.hi) = q11EdgeS000G020082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P08.a.lo = N3.frac (1692871767031) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692871767031 : Int) * 1099511627776 = (1692871767031 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082P08AtanValue.lo = q11EdgeS000G020082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P08.a.hi = N3.frac (1692871767033) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692871767033 : Int) * 1099511627776 = (1692871767033 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082P08AtanValue.hi = q11EdgeS000G020082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P08_exact : edge (q11EdgeS000G020082X - pinnedEdge 8) q11EdgeS000G020082Y = q11EdgeS000G020082P08 := by
  rw [q11EdgeS000G020082P08U_exact]
  exact q11EdgeS000G020082P08AtU_exact

end Li2Lean.P0.Q11Data
end
