/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082P02U : Rat := ((148757594640290486461 : Rat) / 78401692340371445000)
def q11EdgeS001G037082P02LogArgument : Rat := ((22242181518019816389379339220464024304521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082P02AtanArgument : Rat := ((148757594640290486461 : Rat) / 10647044418750000000)
theorem q11EdgeS001G037082P02U_exact : q11EdgeS001G037082X - pinnedEdge 2 = q11EdgeS001G037082P02U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (16 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (148757594640290486461 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 2) = N3.frac (148757594640290486461) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P02U = N3.frac (148757594640290486461) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148757594640290486461 : Int) * 78401692340371445000 = (148757594640290486461 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 2) = q11EdgeS001G037082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P02LogArgument_exact : q11EdgeS001G037082P02U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P02LogArgument := by
  have hBridge1 : q11EdgeS001G037082P02U = N3.frac (148757594640290486461) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148757594640290486461 : Int) * (148757594640290486461 : Int) * (6146825361834258508822600571388025000000 : Int) = (22128821963164980864027776720464024304521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082P02U * q11EdgeS001G037082P02U) = N3.frac (22128821963164980864027776720464024304521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02U ^ 2) = (q11EdgeS001G037082P02U * q11EdgeS001G037082P02U) := pow_two q11EdgeS001G037082P02U
  have hBridge8 : (q11EdgeS001G037082P02U ^ 2) = N3.frac (22128821963164980864027776720464024304521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22128821963164980864027776720464024304521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (22242181518019816389379339220464024304521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P02U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (22242181518019816389379339220464024304521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P02LogArgument = N3.frac (22242181518019816389379339220464024304521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22242181518019816389379339220464024304521 : Int) * 6146825361834258508822600571388025000000 = (22242181518019816389379339220464024304521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082P02U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P02AtanArgument_exact : q11EdgeS001G037082P02U / q11EdgeS001G037082Y = q11EdgeS001G037082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P02U = N3.frac (148757594640290486461) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148757594640290486461 : Int) * 15680338468074289 * (10647044418750000000 : Int) = (148757594640290486461 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P02U / q11EdgeS001G037082Y) = N3.frac (148757594640290486461) (10647044418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P02AtanArgument = N3.frac (148757594640290486461) (10647044418750000000) := rfl
  have hInt10 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148757594640290486461 : Int) * 10647044418750000000 = (148757594640290486461 : Int) * 10647044418750000000 := rfl
  have hBridge13 : (q11EdgeS001G037082P02U / q11EdgeS001G037082Y) = q11EdgeS001G037082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P02LogK : Int := 2
def q11EdgeS001G037082P02LogDown : Rat := ((248660240923 : Rat) / 274877906944)
def q11EdgeS001G037082P02LogUp : Rat := ((994640963693 : Rat) / 1099511627776)
def q11EdgeS001G037082P02LogY : Rat := ((-26217666021 : Rat) / 523538147867)
theorem q11EdgeS001G037082P02LogK_exact : logRed q11EdgeS001G037082P02LogArgument = q11EdgeS001G037082P02LogK := by
  have hBridge1 : q11EdgeS001G037082P02LogArgument = N3.frac (22242181518019816389379339220464024304521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (94254694939639229524051842989562677881 : Int) * 22242181518019816389379339220464024304521 + (-341058987422972634210706239542220638775 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P02LogArgument.num = (22242181518019816389379339220464024304521 : Int) ∧ q11EdgeS001G037082P02LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (94254694939639229524051842989562677881) (-341058987422972634210706239542220638775) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22242181518019816389379339220464024304521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22242181518019816389379339220464024304521 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22242181518019816389379339220464024304521 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22242181518019816389379339220464024304521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (22242181518019816389379339220464024304521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P02LogArgument / pow2z (2 : Int)) = N3.frac (22242181518019816389379339220464024304521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24587301447337034035290402285552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24587301447337034035290402285552099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22242181518019816389379339220464024304521 : Int) * 3 ≤ (4 : Int) * 24587301447337034035290402285552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31622661235288686973023591480816327086437 rfl
  have hBridge42 : (q11EdgeS001G037082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24587301447337034035290402285552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24587301447337034035290402285552099999999 rfl
  have hInt45 : (2 : Int) * 24587301447337034035290402285552100000000 ≤ (22242181518019816389379339220464024304521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17551941659385381097557213090287872913563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G037082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22242181518019816389379339220464024304521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G037082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G037082P02LogDown_exact : rdn (q11EdgeS001G037082P02LogArgument / pow2z q11EdgeS001G037082P02LogK) = q11EdgeS001G037082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogArgument = N3.frac (22242181518019816389379339220464024304521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22242181518019816389379339220464024304521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (22242181518019816389379339220464024304521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P02LogArgument / pow2z q11EdgeS001G037082P02LogK) = N3.frac (22242181518019816389379339220464024304521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24587301447337034035290402285552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994640963692 : Int) * 24587301447337034035290402285552100000000 ≤ (22242181518019816389379339220464024304521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217074528871038255778180837157825975296 rfl
  have hInt18 : (22242181518019816389379339220464024304521 : Int) * 1099511627776 < ((994640963692 : Int)+1) * 24587301447337034035290402285552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22370226918465995779512221448394274024703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P02LogArgument / pow2z q11EdgeS001G037082P02LogK)) = N3.frac (994640963692) 1099511627776 := root129_rdn_cert (994640963692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P02LogDown = N3.frac (248660240923) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994640963692 : Int) * 274877906944 = (248660240923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P02LogArgument / pow2z q11EdgeS001G037082P02LogK)) = q11EdgeS001G037082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P02LogUp_exact : rup (q11EdgeS001G037082P02LogArgument / pow2z q11EdgeS001G037082P02LogK) = q11EdgeS001G037082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogArgument = N3.frac (22242181518019816389379339220464024304521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22242181518019816389379339220464024304521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (22242181518019816389379339220464024304521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P02LogArgument / pow2z q11EdgeS001G037082P02LogK) = N3.frac (22242181518019816389379339220464024304521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24587301447337034035290402285552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994640963693 : Int)-1) * 24587301447337034035290402285552100000000 < (22242181518019816389379339220464024304521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217074528871038255778180837157825975295 rfl
  have hInt18 : (22242181518019816389379339220464024304521 : Int) * 1099511627776 ≤ (994640963693 : Int) * 24587301447337034035290402285552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22370226918465995779512221448394274024704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P02LogArgument / pow2z q11EdgeS001G037082P02LogK)) = N3.frac (994640963693) 1099511627776 := root129_rup_cert (994640963693 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P02LogUp = N3.frac (994640963693) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994640963693 : Int) * 1099511627776 = (994640963693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P02LogArgument / pow2z q11EdgeS001G037082P02LogK)) = q11EdgeS001G037082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P02LogY_exact : logCoordinate q11EdgeS001G037082P02LogDown = q11EdgeS001G037082P02LogY := by
  have hBridge1 : q11EdgeS001G037082P02LogDown = N3.frac (248660240923) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((248660240923 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-26217666021 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P02LogDown - (1 : Rat)) = N3.frac (-26217666021) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((248660240923 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (523538147867 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P02LogDown + (1 : Rat)) = N3.frac (523538147867) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26217666021 : Int) * 274877906944 * (523538147867 : Int) = (-26217666021 : Int) * 274877906944 * (523538147867 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P02LogDown - (1 : Rat)) / (q11EdgeS001G037082P02LogDown + (1 : Rat))) = N3.frac (-26217666021) (523538147867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P02LogDown = ((q11EdgeS001G037082P02LogDown - (1 : Rat)) / (q11EdgeS001G037082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P02LogDown = N3.frac (-26217666021) (523538147867) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt23 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26217666021 : Int) * 523538147867 = (-26217666021 : Int) * 523538147867 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P02LogDown = q11EdgeS001G037082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P02LogH0 : Rat := ((85154861534794520347643135002496700951632378369556304608599548663203338880496867191878828850898282732259108914860944884 : Rat) / 85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695)
def q11EdgeS001G037082P02LogH1 : Rat := ((310887670998263824941419782437649638525137236909454453994985326150403515726959851475971091615287 : Rat) / 931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765)
def q11EdgeS001G037082P02LogH2 : Rat := ((226914079295060437780624173512635648761849377347236076564689502674644384 : Rat) / 1132537739758849244272542607768671913281413252627737853272699481712837295)
def q11EdgeS001G037082P02LogH3 : Rat := ((118286716665253666369593758504203819512210321985 : Rat) / 826391828509233984586648751457543027534501763931)
def q11EdgeS001G037082P02LogH4 : Rat := ((3021200409096394604898548 : Rat) / 27135127034928866908319211)
def q11EdgeS001G037082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P02LogP1 : Rat := ((687366011588697972441 : Rat) / 274092192272008756649689)
def q11EdgeS001G037082P02LogP2 : Rat := ((472472033887354075347681508458144395498481 : Rat) / 75126529864475816780604431950685729775863796721)
def q11EdgeS001G037082P02LogP3 : Rat := ((324761217520350722500890064114775919755335239272454372195362121 : Rat) / 20591595268342713532228047413975852968752968229595233695867263303869769)
def q11EdgeS001G037082P02LogP4 : Rat := ((223229822805653057728105783311591187683291956855454276147366858705364577576473307361 : Rat) / 5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841)
def q11EdgeS001G037082P02LogP5 : Rat := ((153440592969573514614572451938346605235716550454754776441357188301845252630287961757679796637778100438201 : Rat) / 1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449)
def q11EdgeS001G037082P02LogP6 : Rat := ((105469848405300557083201556017443608024464766852926794794193279348102445331325238177088855702917387642532750017452382321618641 : Rat) / 424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361)
theorem q11EdgeS001G037082P02LogH6_exact : hsum (q11EdgeS001G037082P02LogY ^ 2) 6 0 = q11EdgeS001G037082P02LogH6 := by
  have hBridge1 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt2 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge6 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge8 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P02LogH5_exact : hsum (q11EdgeS001G037082P02LogY ^ 2) 5 1 = q11EdgeS001G037082P02LogH5 := by
  have hBridge1 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt2 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge6 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge8 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (687366011588697972441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 274092192272008756649689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH6)) = q11EdgeS001G037082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 5 0 q11EdgeS001G037082P02LogH6 q11EdgeS001G037082P02LogH5 q11EdgeS001G037082P02LogH6_exact hBridge32
theorem q11EdgeS001G037082P02LogH4_exact : hsum (q11EdgeS001G037082P02LogY ^ 2) 4 2 = q11EdgeS001G037082P02LogH4 := by
  have hBridge1 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt2 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge6 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge8 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogH4 = N3.frac (3021200409096394604898548) (27135127034928866908319211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3015014114992096323146579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (687366011588697972441 : Int) * (1 : Int) * (3015014114992096323146579 : Int) = (687366011588697972441 : Int) * 274092192272008756649689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH5) = N3.frac (687366011588697972441) (3015014114992096323146579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3015014114992096323146579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27135127034928866908319211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3015014114992096323146579 + (687366011588697972441 : Int) * 9) * (27135127034928866908319211 : Int) = (3021200409096394604898548 : Int) * 9 * 3015014114992096323146579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH5)) = N3.frac (3021200409096394604898548) (27135127034928866908319211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27135127034928866908319211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27135127034928866908319211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3021200409096394604898548 : Int) * 27135127034928866908319211 = (3021200409096394604898548 : Int) * 27135127034928866908319211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH5)) = q11EdgeS001G037082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 4 1 q11EdgeS001G037082P02LogH5 q11EdgeS001G037082P02LogH4 q11EdgeS001G037082P02LogH5_exact hBridge32
theorem q11EdgeS001G037082P02LogH3_exact : hsum (q11EdgeS001G037082P02LogY ^ 2) 3 3 = q11EdgeS001G037082P02LogH3 := by
  have hBridge1 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt2 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge6 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge8 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogH3 = N3.frac (118286716665253666369593758504203819512210321985) (826391828509233984586648751457543027534501763931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P02LogH4 = N3.frac (3021200409096394604898548) (27135127034928866908319211) := rfl
  have hInt19 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27135127034928866908319211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826391828509233984586648751457543027534501763931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (687366011588697972441 : Int) * (3021200409096394604898548 : Int) * (826391828509233984586648751457543027534501763931 : Int) = (230741163934525714358222581697672721567212852 : Int) * 274092192272008756649689 * 27135127034928866908319211 := rfl
  have hBridge23 : ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH4) = N3.frac (230741163934525714358222581697672721567212852) (826391828509233984586648751457543027534501763931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826391828509233984586648751457543027534501763931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (826391828509233984586648751457543027534501763931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 826391828509233984586648751457543027534501763931 + (230741163934525714358222581697672721567212852 : Int) * 7) * (826391828509233984586648751457543027534501763931 : Int) = (118286716665253666369593758504203819512210321985 : Int) * 7 * 826391828509233984586648751457543027534501763931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH4)) = N3.frac (118286716665253666369593758504203819512210321985) (826391828509233984586648751457543027534501763931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (826391828509233984586648751457543027534501763931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (826391828509233984586648751457543027534501763931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118286716665253666369593758504203819512210321985 : Int) * 826391828509233984586648751457543027534501763931 = (118286716665253666369593758504203819512210321985 : Int) * 826391828509233984586648751457543027534501763931 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH4)) = q11EdgeS001G037082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 3 2 q11EdgeS001G037082P02LogH4 q11EdgeS001G037082P02LogH3 q11EdgeS001G037082P02LogH4_exact hBridge32
theorem q11EdgeS001G037082P02LogH2_exact : hsum (q11EdgeS001G037082P02LogY ^ 2) 2 4 = q11EdgeS001G037082P02LogH2 := by
  have hBridge1 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt2 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge6 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge8 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogH2 = N3.frac (226914079295060437780624173512635648761849377347236076564689502674644384) (1132537739758849244272542607768671913281413252627737853272699481712837295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P02LogH3 = N3.frac (118286716665253666369593758504203819512210321985) (826391828509233984586648751457543027534501763931) := rfl
  have hInt19 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (826391828509233984586648751457543027534501763931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226507547951769848854508521553734382656282650525547570654539896342567459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (687366011588697972441 : Int) * (118286716665253666369593758504203819512210321985 : Int) * (226507547951769848854508521553734382656282650525547570654539896342567459 : Int) = (81306268658117785223130391780253221113345364337701182029921266415385 : Int) * 274092192272008756649689 * 826391828509233984586648751457543027534501763931 := rfl
  have hBridge23 : ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH3) = N3.frac (81306268658117785223130391780253221113345364337701182029921266415385) (226507547951769848854508521553734382656282650525547570654539896342567459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226507547951769848854508521553734382656282650525547570654539896342567459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1132537739758849244272542607768671913281413252627737853272699481712837295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226507547951769848854508521553734382656282650525547570654539896342567459 + (81306268658117785223130391780253221113345364337701182029921266415385 : Int) * 5) * (1132537739758849244272542607768671913281413252627737853272699481712837295 : Int) = (226914079295060437780624173512635648761849377347236076564689502674644384 : Int) * 5 * 226507547951769848854508521553734382656282650525547570654539896342567459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH3)) = N3.frac (226914079295060437780624173512635648761849377347236076564689502674644384) (1132537739758849244272542607768671913281413252627737853272699481712837295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1132537739758849244272542607768671913281413252627737853272699481712837295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1132537739758849244272542607768671913281413252627737853272699481712837295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226914079295060437780624173512635648761849377347236076564689502674644384 : Int) * 1132537739758849244272542607768671913281413252627737853272699481712837295 = (226914079295060437780624173512635648761849377347236076564689502674644384 : Int) * 1132537739758849244272542607768671913281413252627737853272699481712837295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH3)) = q11EdgeS001G037082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 2 3 q11EdgeS001G037082P02LogH3 q11EdgeS001G037082P02LogH2 q11EdgeS001G037082P02LogH3_exact hBridge32
theorem q11EdgeS001G037082P02LogH1_exact : hsum (q11EdgeS001G037082P02LogY ^ 2) 1 5 = q11EdgeS001G037082P02LogH1 := by
  have hBridge1 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt2 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge6 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge8 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogH1 = N3.frac (310887670998263824941419782437649638525137236909454453994985326150403515726959851475971091615287) (931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P02LogH2 = N3.frac (226914079295060437780624173512635648761849377347236076564689502674644384) (1132537739758849244272542607768671913281413252627737853272699481712837295) := rfl
  have hInt19 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1132537739758849244272542607768671913281413252627737853272699481712837295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310419751921288723210858283309012959998472788473024211641961373949215381663341115417886569351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (687366011588697972441 : Int) * (226914079295060437780624173512635648761849377347236076564689502674644384 : Int) * (310419751921288723210858283309012959998472788473024211641961373949215381663341115417886569351255 : Int) = (155973025658367243520499709545559508888149478810080784341317400396044687872912019361507421344 : Int) * 274092192272008756649689 * 1132537739758849244272542607768671913281413252627737853272699481712837295 := rfl
  have hBridge23 : ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH2) = N3.frac (155973025658367243520499709545559508888149478810080784341317400396044687872912019361507421344) (310419751921288723210858283309012959998472788473024211641961373949215381663341115417886569351255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310419751921288723210858283309012959998472788473024211641961373949215381663341115417886569351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 310419751921288723210858283309012959998472788473024211641961373949215381663341115417886569351255 + (155973025658367243520499709545559508888149478810080784341317400396044687872912019361507421344 : Int) * 3) * (931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765 : Int) = (310887670998263824941419782437649638525137236909454453994985326150403515726959851475971091615287 : Int) * 3 * 310419751921288723210858283309012959998472788473024211641961373949215381663341115417886569351255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH2)) = N3.frac (310887670998263824941419782437649638525137236909454453994985326150403515726959851475971091615287) (931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310887670998263824941419782437649638525137236909454453994985326150403515726959851475971091615287 : Int) * 931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765 = (310887670998263824941419782437649638525137236909454453994985326150403515726959851475971091615287 : Int) * 931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH2)) = q11EdgeS001G037082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 1 4 q11EdgeS001G037082P02LogH2 q11EdgeS001G037082P02LogH1 q11EdgeS001G037082P02LogH2_exact hBridge32
theorem q11EdgeS001G037082P02LogH0_exact : hsum (q11EdgeS001G037082P02LogY ^ 2) 0 6 = q11EdgeS001G037082P02LogH0 := by
  have hBridge1 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt2 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge6 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge8 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P02LogH0 = N3.frac (85154861534794520347643135002496700951632378369556304608599548663203338880496867191878828850898282732259108914860944884) (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P02LogH1 = N3.frac (310887670998263824941419782437649638525137236909454453994985326150403515726959851475971091615287) (931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765) := rfl
  have hInt19 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (687366011588697972441 : Int) * (310887670998263824941419782437649638525137236909454453994985326150403515726959851475971091615287 : Int) * (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 : Int) = (71231206155391978283056205568288759923169062821099509736193661269940474843968601262883344106610018225201970833435189 : Int) * 274092192272008756649689 * 931259255763866169632574849927038879995418365419072634925884121847646144990023346253659708053765 := rfl
  have hBridge23 : ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH1) = N3.frac (71231206155391978283056205568288759923169062821099509736193661269940474843968601262883344106610018225201970833435189) (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 + (71231206155391978283056205568288759923169062821099509736193661269940474843968601262883344106610018225201970833435189 : Int) * 1) * (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 : Int) = (85154861534794520347643135002496700951632378369556304608599548663203338880496867191878828850898282732259108914860944884 : Int) * 1 * 85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH1)) = N3.frac (85154861534794520347643135002496700951632378369556304608599548663203338880496867191878828850898282732259108914860944884) (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85154861534794520347643135002496700951632378369556304608599548663203338880496867191878828850898282732259108914860944884 : Int) * 85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 = (85154861534794520347643135002496700951632378369556304608599548663203338880496867191878828850898282732259108914860944884 : Int) * 85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P02LogY ^ 2) * q11EdgeS001G037082P02LogH1)) = q11EdgeS001G037082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 0 5 q11EdgeS001G037082P02LogH1 q11EdgeS001G037082P02LogH0 q11EdgeS001G037082P02LogH1_exact hBridge32
theorem q11EdgeS001G037082P02LogP0_exact : (q11EdgeS001G037082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P02LogP0 := by
  have hBridge1 : q11EdgeS001G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P02LogP1_exact : (q11EdgeS001G037082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P02LogP1 := by
  have hBridge1 : q11EdgeS001G037082P02LogP1 = N3.frac (687366011588697972441) (274092192272008756649689) := rfl
  have hBridge2 : q11EdgeS001G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt4 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge8 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge10 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (687366011588697972441 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 1 * 274092192272008756649689 := rfl
  have hBridge15 : (q11EdgeS001G037082P02LogP0 * (q11EdgeS001G037082P02LogY ^ 2)) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (687366011588697972441 : Int) * 274092192272008756649689 = (687366011588697972441 : Int) * 274092192272008756649689 := rfl
  have hBridge19 : (q11EdgeS001G037082P02LogP0 * (q11EdgeS001G037082P02LogY ^ 2)) = q11EdgeS001G037082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 0 q11EdgeS001G037082P02LogP0 q11EdgeS001G037082P02LogP1 q11EdgeS001G037082P02LogP0_exact hBridge19
theorem q11EdgeS001G037082P02LogP2_exact : (q11EdgeS001G037082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P02LogP2 := by
  have hBridge1 : q11EdgeS001G037082P02LogP2 = N3.frac (472472033887354075347681508458144395498481) (75126529864475816780604431950685729775863796721) := rfl
  have hBridge2 : q11EdgeS001G037082P02LogP1 = N3.frac (687366011588697972441) (274092192272008756649689) := rfl
  have hBridge3 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt4 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge8 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge10 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge9.trans hBridge8
  have hInt11 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75126529864475816780604431950685729775863796721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (687366011588697972441 : Int) * (687366011588697972441 : Int) * (75126529864475816780604431950685729775863796721 : Int) = (472472033887354075347681508458144395498481 : Int) * 274092192272008756649689 * 274092192272008756649689 := rfl
  have hBridge15 : (q11EdgeS001G037082P02LogP1 * (q11EdgeS001G037082P02LogY ^ 2)) = N3.frac (472472033887354075347681508458144395498481) (75126529864475816780604431950685729775863796721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75126529864475816780604431950685729775863796721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75126529864475816780604431950685729775863796721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472472033887354075347681508458144395498481 : Int) * 75126529864475816780604431950685729775863796721 = (472472033887354075347681508458144395498481 : Int) * 75126529864475816780604431950685729775863796721 := rfl
  have hBridge19 : (q11EdgeS001G037082P02LogP1 * (q11EdgeS001G037082P02LogY ^ 2)) = q11EdgeS001G037082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 1 q11EdgeS001G037082P02LogP1 q11EdgeS001G037082P02LogP2 q11EdgeS001G037082P02LogP1_exact hBridge19
theorem q11EdgeS001G037082P02LogP3_exact : (q11EdgeS001G037082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P02LogP3 := by
  have hBridge1 : q11EdgeS001G037082P02LogP3 = N3.frac (324761217520350722500890064114775919755335239272454372195362121) (20591595268342713532228047413975852968752968229595233695867263303869769) := rfl
  have hBridge2 : q11EdgeS001G037082P02LogP2 = N3.frac (472472033887354075347681508458144395498481) (75126529864475816780604431950685729775863796721) := rfl
  have hBridge3 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt4 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge8 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge10 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge9.trans hBridge8
  have hInt11 : (75126529864475816780604431950685729775863796721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20591595268342713532228047413975852968752968229595233695867263303869769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (472472033887354075347681508458144395498481 : Int) * (687366011588697972441 : Int) * (20591595268342713532228047413975852968752968229595233695867263303869769 : Int) = (324761217520350722500890064114775919755335239272454372195362121 : Int) * 75126529864475816780604431950685729775863796721 * 274092192272008756649689 := rfl
  have hBridge15 : (q11EdgeS001G037082P02LogP2 * (q11EdgeS001G037082P02LogY ^ 2)) = N3.frac (324761217520350722500890064114775919755335239272454372195362121) (20591595268342713532228047413975852968752968229595233695867263303869769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20591595268342713532228047413975852968752968229595233695867263303869769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20591595268342713532228047413975852968752968229595233695867263303869769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (324761217520350722500890064114775919755335239272454372195362121 : Int) * 20591595268342713532228047413975852968752968229595233695867263303869769 = (324761217520350722500890064114775919755335239272454372195362121 : Int) * 20591595268342713532228047413975852968752968229595233695867263303869769 := rfl
  have hBridge19 : (q11EdgeS001G037082P02LogP2 * (q11EdgeS001G037082P02LogY ^ 2)) = q11EdgeS001G037082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 2 q11EdgeS001G037082P02LogP2 q11EdgeS001G037082P02LogP3 q11EdgeS001G037082P02LogP2_exact hBridge19
theorem q11EdgeS001G037082P02LogP4_exact : (q11EdgeS001G037082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P02LogP4 := by
  have hBridge1 : q11EdgeS001G037082P02LogP4 = N3.frac (223229822805653057728105783311591187683291956855454276147366858705364577576473307361) (5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841) := rfl
  have hBridge2 : q11EdgeS001G037082P02LogP3 = N3.frac (324761217520350722500890064114775919755335239272454372195362121) (20591595268342713532228047413975852968752968229595233695867263303869769) := rfl
  have hBridge3 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt4 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge8 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge10 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge9.trans hBridge8
  have hInt11 : (20591595268342713532228047413975852968752968229595233695867263303869769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (324761217520350722500890064114775919755335239272454372195362121 : Int) * (687366011588697972441 : Int) * (5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841 : Int) = (223229822805653057728105783311591187683291956855454276147366858705364577576473307361 : Int) * 20591595268342713532228047413975852968752968229595233695867263303869769 * 274092192272008756649689 := rfl
  have hBridge15 : (q11EdgeS001G037082P02LogP3 * (q11EdgeS001G037082P02LogY ^ 2)) = N3.frac (223229822805653057728105783311591187683291956855454276147366858705364577576473307361) (5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223229822805653057728105783311591187683291956855454276147366858705364577576473307361 : Int) * 5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841 = (223229822805653057728105783311591187683291956855454276147366858705364577576473307361 : Int) * 5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841 := rfl
  have hBridge19 : (q11EdgeS001G037082P02LogP3 * (q11EdgeS001G037082P02LogY ^ 2)) = q11EdgeS001G037082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 3 q11EdgeS001G037082P02LogP3 q11EdgeS001G037082P02LogP4 q11EdgeS001G037082P02LogP3_exact hBridge19
theorem q11EdgeS001G037082P02LogP5_exact : (q11EdgeS001G037082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P02LogP5 := by
  have hBridge1 : q11EdgeS001G037082P02LogP5 = N3.frac (153440592969573514614572451938346605235716550454754776441357188301845252630287961757679796637778100438201) (1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449) := rfl
  have hBridge2 : q11EdgeS001G037082P02LogP4 = N3.frac (223229822805653057728105783311591187683291956855454276147366858705364577576473307361) (5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841) := rfl
  have hBridge3 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt4 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge8 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge10 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge9.trans hBridge8
  have hInt11 : (5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223229822805653057728105783311591187683291956855454276147366858705364577576473307361 : Int) * (687366011588697972441 : Int) * (1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449 : Int) = (153440592969573514614572451938346605235716550454754776441357188301845252630287961757679796637778100438201 : Int) * 5643995489477976785651968787436599272699505244964076575308388617258461484788020280325210351841 * 274092192272008756649689 := rfl
  have hBridge15 : (q11EdgeS001G037082P02LogP4 * (q11EdgeS001G037082P02LogY ^ 2)) = N3.frac (153440592969573514614572451938346605235716550454754776441357188301845252630287961757679796637778100438201) (1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153440592969573514614572451938346605235716550454754776441357188301845252630287961757679796637778100438201 : Int) * 1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449 = (153440592969573514614572451938346605235716550454754776441357188301845252630287961757679796637778100438201 : Int) * 1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449 := rfl
  have hBridge19 : (q11EdgeS001G037082P02LogP4 * (q11EdgeS001G037082P02LogY ^ 2)) = q11EdgeS001G037082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 4 q11EdgeS001G037082P02LogP4 q11EdgeS001G037082P02LogP5 q11EdgeS001G037082P02LogP4_exact hBridge19
theorem q11EdgeS001G037082P02LogP6_exact : (q11EdgeS001G037082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P02LogP6 := by
  have hBridge1 : q11EdgeS001G037082P02LogP6 = N3.frac (105469848405300557083201556017443608024464766852926794794193279348102445331325238177088855702917387642532750017452382321618641) (424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361) := rfl
  have hBridge2 : q11EdgeS001G037082P02LogP5 = N3.frac (153440592969573514614572451938346605235716550454754776441357188301845252630287961757679796637778100438201) (1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449) := rfl
  have hBridge3 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hInt4 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge8 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge10 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge9.trans hBridge8
  have hInt11 : (1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153440592969573514614572451938346605235716550454754776441357188301845252630287961757679796637778100438201 : Int) * (687366011588697972441 : Int) * (424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361 : Int) = (105469848405300557083201556017443608024464766852926794794193279348102445331325238177088855702917387642532750017452382321618641 : Int) * 1546975096884347788533819614489607494394712896486094638161151909126061789193689065283926281941666776618798308073227449 * 274092192272008756649689 := rfl
  have hBridge15 : (q11EdgeS001G037082P02LogP5 * (q11EdgeS001G037082P02LogY ^ 2)) = N3.frac (105469848405300557083201556017443608024464766852926794794193279348102445331325238177088855702917387642532750017452382321618641) (424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105469848405300557083201556017443608024464766852926794794193279348102445331325238177088855702917387642532750017452382321618641 : Int) * 424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361 = (105469848405300557083201556017443608024464766852926794794193279348102445331325238177088855702917387642532750017452382321618641 : Int) * 424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361 := rfl
  have hBridge19 : (q11EdgeS001G037082P02LogP5 * (q11EdgeS001G037082P02LogY ^ 2)) = q11EdgeS001G037082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02LogY ^ 2) 5 q11EdgeS001G037082P02LogP5 q11EdgeS001G037082P02LogP6 q11EdgeS001G037082P02LogP5_exact hBridge19
def q11EdgeS001G037082P02LogPositive : QI := ⟨((1414032214471 : Rat) / 1099511627776), ((1414032214473 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P02LogPositive_exact : logPos q11EdgeS001G037082P02LogArgument q11EdgeS001G037082P02LogK = q11EdgeS001G037082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P02LogArgument q11EdgeS001G037082P02LogK q11EdgeS001G037082P02LogDown q11EdgeS001G037082P02LogUp q11EdgeS001G037082P02LogY q11EdgeS001G037082P02LogH0 q11EdgeS001G037082P02LogP6 q11EdgeS001G037082P02LogPositive
    q11EdgeS001G037082P02LogDown_exact q11EdgeS001G037082P02LogUp_exact q11EdgeS001G037082P02LogY_exact q11EdgeS001G037082P02LogH0_exact q11EdgeS001G037082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P02LogDown = N3.frac (248660240923) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G037082P02LogUp = N3.frac (994640963693) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082P02LogY = N3.frac (-26217666021) (523538147867) := rfl
  have hBridge7 : q11EdgeS001G037082P02LogH0 = N3.frac (85154861534794520347643135002496700951632378369556304608599548663203338880496867191878828850898282732259108914860944884) (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695) := rfl
  have hBridge8 : q11EdgeS001G037082P02LogP6 = N3.frac (105469848405300557083201556017443608024464766852926794794193279348102445331325238177088855702917387642532750017452382321618641) (424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (248660240923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248660240922 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (523538147867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523538147866 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26217666021 : Int) * 1 < (0 : Int) * 523538147867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26217666020 rfl
  have hBridge16 : q11EdgeS001G037082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082P02LogY) = N3.frac (26217666021) (523538147867) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26217666021) (523538147867))
  have hInt18 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26217666021 : Int) * (85154861534794520347643135002496700951632378369556304608599548663203338880496867191878828850898282732259108914860944884 : Int) * (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 : Int) = (-2232561719783742205335396527988873506704210570862931708183206091383202150780950894573471258313470382516800680364887976625200586564 : Int) * 523538147867 * 85083630328639128369360078796928412191709209306735205098863355001933398405652898590615945506791672714033906944027509695 := rfl
  have hBridge22 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0) = N3.frac (-2232561719783742205335396527988873506704210570862931708183206091383202150780950894573471258313470382516800680364887976625200586564) (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2232561719783742205335396527988873506704210570862931708183206091383202150780950894573471258313470382516800680364887976625200586564 : Int) * (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 : Int) = (-4465123439567484410670793055977747013408421141725863416366412182766404301561901789146942516626940765033601360729775953250401173128 : Int) * 1 * 44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) = N3.frac (-4465123439567484410670793055977747013408421141725863416366412182766404301561901789146942516626940765033601360729775953250401173128) (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221987397268339360891065822796673365036357423584719235251234201471796844062583240729913776617279477739923745647864133638464085037628692989303625884350987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26217666021 : Int) * (105469848405300557083201556017443608024464766852926794794193279348102445331325238177088855702917387642532750017452382321618641 : Int) * (221987397268339360891065822796673365036357423584719235251234201471796844062583240729913776617279477739923745647864133638464085037628692989303625884350987 : Int) = (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461 : Int) * 523538147867 * 424013795695234028521130705818181847008741012005264208269182976846986477828225885616014020441943692818927603328690968439572017281330512113361 := rfl
  have hBridge32 : ((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) = N3.frac (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461) (221987397268339360891065822796673365036357423584719235251234201471796844062583240729913776617279477739923745647864133638464085037628692989303625884350987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (523538147867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26217666021 : Int) * (-26217666021 : Int) * (274092192272008756649689 : Int) = (687366011588697972441 : Int) * 523538147867 * 523538147867 := rfl
  have hBridge37 : (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) = N3.frac (687366011588697972441) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082P02LogY ^ 2) = (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogY) := pow_two q11EdgeS001G037082P02LogY
  have hBridge39 : (q11EdgeS001G037082P02LogY ^ 2) = N3.frac (687366011588697972441) (274092192272008756649689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 274092192272008756649689 - (687366011588697972441 : Int) * 1) * (274092192272008756649689 : Int) = (273404826260420058677248 : Int) * 1 * 274092192272008756649689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2)) = N3.frac (273404826260420058677248) (274092192272008756649689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (221987397268339360891065822796673365036357423584719235251234201471796844062583240729913776617279477739923745647864133638464085037628692989303625884350987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (274092192272008756649689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (221430699207666886476119721053934519401224856403857619605481415035045888880732656279308717467274570742612426088862620445956851233775304863325520012509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (273404826260420058677248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461 : Int) * 274092192272008756649689 * (221430699207666886476119721053934519401224856403857619605481415035045888880732656279308717467274570742612426088862620445956851233775304863325520012509184 : Int) = (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461 : Int) * 221987397268339360891065822796673365036357423584719235251234201471796844062583240729913776617279477739923745647864133638464085037628692989303625884350987 * (273404826260420058677248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))) = N3.frac (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461) (221430699207666886476119721053934519401224856403857619605481415035045888880732656279308717467274570742612426088862620445956851233775304863325520012509184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (221430699207666886476119721053934519401224856403857619605481415035045888880732656279308717467274570742612426088862620445956851233775304863325520012509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461 : Int) * (110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592 : Int) = (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461 : Int) * 1 * 221430699207666886476119721053934519401224856403857619605481415035045888880732656279308717467274570742612426088862620445956851233775304863325520012509184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2)))) = N3.frac (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461) (110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G037082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G037082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G037082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((994640963693 : Int) * 274877906944 - (248660240923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G037082P02LogUp - q11EdgeS001G037082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994640963692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (248660240923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (994640963692 : Int) = (1 : Int) * 1099511627776 * (248660240923 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082P02LogUp - q11EdgeS001G037082P02LogDown) / q11EdgeS001G037082P02LogDown) = N3.frac (1) (994640963692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4465123439567484410670793055977747013408421141725863416366412182766404301561901789146942516626940765033601360729775953250401173128 : Int) * 110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592 - (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461 : Int) * 44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565) * (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) = (-610393149113138801429769554208213650681658994459388120168370228469279136993563950676453269522536237223276541346641973646896446970291845117212330185656227 : Int) * 44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 * 110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) = N3.frac (-610393149113138801429769554208213650681658994459388120168370228469279136993563950676453269522536237223276541346641973646896446970291845117212330185656227) (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-610393149113138801429769554208213650681658994459388120168370228469279136993563950676453269522536237223276541346641973646896446970291845117212330185656227 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560) * (580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 : Int) = (746844331490850467234721392350381174099596742829268544814225959475546151472927000459201284363576926736203910550836745291237276725485502715471488894866734285201076602829 : Int) * 6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) + ((q11EdgeS001G037082P02LogK : Rat) * L2.lo)) = N3.frac (746844331490850467234721392350381174099596742829268544814225959475546151472927000459201284363576926736203910550836745291237276725485502715471488894866734285201076602829) (580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4465123439567484410670793055977747013408421141725863416366412182766404301561901789146942516626940765033601360729775953250401173128 : Int) * 110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592 + (2765173260775669451732624305092859365386652854631665932276160828071306511790095783855194472860149264565716174512248480979002137865897461 : Int) * 44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565) * (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) = (-610393149113138497260710868884573960092985434244857927636556218986026586615872862832736972612000013151884526730222871418117250622958937426977164936935517 : Int) * 44544526236056237793120031525353078527436581573495188366063295504629921605384529271011046777342713002124152779713992463216686070565 * 110715349603833443238059860526967259700612428201928809802740707517522944440366328139654358733637285371306213044431310222978425616887652431662760006254592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) = N3.frac (-610393149113138497260710868884573960092985434244857927636556218986026586615872862832736972612000013151884526730222871418117250622958937426977164936935517) (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994640963692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-610393149113138497260710868884573960092985434244857927636556218986026586615872862832736972612000013151884526730222871418117250622958937426977164936935517 : Int) * 994640963692 + (1 : Int) * 6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560) * (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) = (-610393149107016344191921252329749968118461259296753609026245881243767337641205044276635520748852903815455306054125680547058719747339540638670751393183837 : Int) * 6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 * 994640963692 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) + ((q11EdgeS001G037082P02LogUp - q11EdgeS001G037082P02LogDown) / q11EdgeS001G037082P02LogDown)) = N3.frac (-610393149107016344191921252329749968118461259296753609026245881243767337641205044276635520748852903815455306054125680547058719747339540638670751393183837) (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-610393149107016344191921252329749968118461259296753609026245881243767337641205044276635520748852903815455306054125680547058719747339540638670751393183837 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560) * (580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 : Int) = (746844331491434350257985990275079561371419130507472214334526988139918020410482350212270711154016878585491250214649038772175369019972478252110626697975906321131987056691 : Int) * 6089344228210839378093292328983199283533683551106084539150738913463761944220148047680989730350050695421841717443722062263813408928820883741451800344002560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) + ((q11EdgeS001G037082P02LogUp - q11EdgeS001G037082P02LogDown) / q11EdgeS001G037082P02LogDown)) + ((q11EdgeS001G037082P02LogK : Rat) * L2.hi)) = N3.frac (746844331491434350257985990275079561371419130507472214334526988139918020410482350212270711154016878585491250214649038772175369019972478252110626697975906321131987056691) (580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414032214471 : Int) * 580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 ≤ (746844331490850467234721392350381174099596742829268544814225959475546151472927000459201284363576926736203910550836745291237276725485502715471488894866734285201076602829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198886320330835953546794416034464547026567343477831038200046125806148835785876318945474336918571295138782477220602463916887068815135569399590179138703563044182036578304 rfl
  have hInt115 : (746844331490850467234721392350381174099596742829268544814225959475546151472927000459201284363576926736203910550836745291237276725485502715471488894866734285201076602829 : Int) * 1099511627776 < ((1414032214471 : Int)+1) * 580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381838799089295670493169528303685409059942699771879477694914174016063568867686994317559504247929816408863255415250546476619306395514005237007625917296436955817963421695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) + ((q11EdgeS001G037082P02LogK : Rat) * L2.lo))) = N3.frac (1414032214471) 1099511627776 := root129_rdn_cert (1414032214471 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414032214473 : Int)-1) * 580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 < (746844331491434350257985990275079561371419130507472214334526988139918020410482350212270711154016878585491250214649038772175369019972478252110626697975906321131987056691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260147374251134471246105734779787844960699250150661626595834618098750736226678108378335188745054442898000151530824539718877916725675528968734713144718875643684602249215 rfl
  have hInt119 : (746844331491434350257985990275079561371419130507472214334526988139918020410482350212270711154016878585491250214649038772175369019972478252110626697975906321131987056691 : Int) * 1099511627776 ≤ (1414032214473 : Int) * 580725119420131624039963944338149956086510043249710515894960299822212404653563313263033841166501111547645732635853010393506375210649574636597805056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320577745168997152793858209558362111125810793099048889299125681723461668426885204884698652421446668649645581105028470674628458484974045667863091911281124356315397750784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) + ((q11EdgeS001G037082P02LogUp - q11EdgeS001G037082P02LogDown) / q11EdgeS001G037082P02LogDown)) + ((q11EdgeS001G037082P02LogK : Rat) * L2.hi))) = N3.frac (1414032214473) 1099511627776 := root129_rup_cert (1414032214473 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082P02LogPositive.lo = N3.frac (1414032214471) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G037082P02LogPositive.hi = N3.frac (1414032214473) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414032214471 : Int) * 1099511627776 = (1414032214471 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) + ((q11EdgeS001G037082P02LogK : Rat) * L2.lo))) = q11EdgeS001G037082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414032214473 : Int) * 1099511627776 = (1414032214473 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082P02LogY * q11EdgeS001G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P02LogY) * q11EdgeS001G037082P02LogP6) / ((1 : Rat) - (q11EdgeS001G037082P02LogY ^ 2))))) + ((q11EdgeS001G037082P02LogUp - q11EdgeS001G037082P02LogDown) / q11EdgeS001G037082P02LogDown)) + ((q11EdgeS001G037082P02LogK : Rat) * L2.hi))) = q11EdgeS001G037082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082P02LogValue : QI := ⟨((1414032214471 : Rat) / 1099511627776), ((1414032214473 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P02LogValue_exact : logI q11EdgeS001G037082P02LogArgument = q11EdgeS001G037082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P02LogArgument q11EdgeS001G037082P02LogK q11EdgeS001G037082P02LogPositive q11EdgeS001G037082P02LogValue q11EdgeS001G037082P02LogK_exact q11EdgeS001G037082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P02LogArgument = N3.frac (22242181518019816389379339220464024304521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (22242181518019816389379339220464024304521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22242181518019816389379339220464024304520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P02LogPositive.lo = N3.frac (1414032214471) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G037082P02LogPositive.hi = N3.frac (1414032214473) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082P02LogValue.lo = N3.frac (1414032214471) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G037082P02LogValue.hi = N3.frac (1414032214473) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1414032214471 : Int) * 1099511627776 = (1414032214471 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G037082P02LogPositive.lo = q11EdgeS001G037082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1414032214473 : Int) * 1099511627776 = (1414032214473 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082P02LogPositive.hi = q11EdgeS001G037082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P02AtanMagnitude : Rat := ((148757594640290486461 : Rat) / 10647044418750000000)
def q11EdgeS001G037082P02AtanReduced : Rat := ((10647044418750000000 : Rat) / 148757594640290486461)
def q11EdgeS001G037082P02AtanRatio : Rat := ((10647044418750000000 : Rat) / 148757594640290486461)
def q11EdgeS001G037082P02AtanDown : Rat := ((78695472107 : Rat) / 1099511627776)
def q11EdgeS001G037082P02AtanUp : Rat := ((19673868027 : Rat) / 274877906944)
def q11EdgeS001G037082P02AtanIndex : Nat := 0
theorem q11EdgeS001G037082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P02AtanArgument = q11EdgeS001G037082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P02AtanArgument = N3.frac (148757594640290486461) (10647044418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (0 : Int) * 10647044418750000000 ≤ (148757594640290486461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148757594640290486461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P02AtanMagnitude = N3.frac (148757594640290486461) (10647044418750000000) := rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148757594640290486461 : Int) * 10647044418750000000 = (148757594640290486461 : Int) * 10647044418750000000 := rfl
  have hBridge11 : q11EdgeS001G037082P02AtanArgument = q11EdgeS001G037082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P02AtanMagnitude = q11EdgeS001G037082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P02AtanMagnitude = N3.frac (148757594640290486461) (10647044418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (1 : Int) * 10647044418750000000 < (148757594640290486461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138110550221540486460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10647044418750000000 * (148757594640290486461 : Int) = (10647044418750000000 : Int) * 1 * (148757594640290486461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P02AtanMagnitude) = N3.frac (10647044418750000000) (148757594640290486461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P02AtanReduced = N3.frac (10647044418750000000) (148757594640290486461) := rfl
  have hInt14 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10647044418750000000 : Int) * 148757594640290486461 = (10647044418750000000 : Int) * 148757594640290486461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P02AtanMagnitude) = q11EdgeS001G037082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P02AtanIndex_exact : atIdx q11EdgeS001G037082P02AtanReduced = q11EdgeS001G037082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P02AtanReduced = N3.frac (10647044418750000000) (148757594640290486461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148757594640290486461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148757594640290486460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10647044418750000000 : Int) * 8 < (1 : Int) * 148757594640290486461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63581239290290486460 rfl
  have hBridge13 : q11EdgeS001G037082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P02AtanIndex]
theorem q11EdgeS001G037082P02AtanRatio_exact : (q11EdgeS001G037082P02AtanReduced - (q11EdgeS001G037082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P02AtanReduced * ((q11EdgeS001G037082P02AtanIndex : Rat) / 4)) = q11EdgeS001G037082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P02AtanReduced = N3.frac (10647044418750000000) (148757594640290486461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10647044418750000000 : Int) * 1 - (0 : Int) * 148757594640290486461) * (148757594640290486461 : Int) = (10647044418750000000 : Int) * 148757594640290486461 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P02AtanReduced - ((q11EdgeS001G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (10647044418750000000) (148757594640290486461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10647044418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148757594640290486461 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P02AtanReduced * ((q11EdgeS001G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P02AtanReduced * ((q11EdgeS001G037082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10647044418750000000 : Int) * 1 * (148757594640290486461 : Int) = (10647044418750000000 : Int) * 148757594640290486461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P02AtanReduced - ((q11EdgeS001G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P02AtanReduced * ((q11EdgeS001G037082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10647044418750000000) (148757594640290486461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P02AtanRatio = N3.frac (10647044418750000000) (148757594640290486461) := rfl
  have hInt35 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148757594640290486461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10647044418750000000 : Int) * 148757594640290486461 = (10647044418750000000 : Int) * 148757594640290486461 := rfl
  have hBridge38 : ((q11EdgeS001G037082P02AtanReduced - ((q11EdgeS001G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P02AtanReduced * ((q11EdgeS001G037082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P02AtanDown_exact : rdn q11EdgeS001G037082P02AtanRatio = q11EdgeS001G037082P02AtanDown := by
  have hBridge1 : q11EdgeS001G037082P02AtanRatio = N3.frac (10647044418750000000) (148757594640290486461) := rfl
  have hInt2 : 0 < (148757594640290486461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78695472107 : Int) * 148757594640290486461 ≤ (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143795599530913356673 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 < ((78695472107 : Int)+1) * 148757594640290486461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4961995109377129787 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P02AtanRatio) = N3.frac (78695472107) 1099511627776 := root129_rdn_cert (78695472107 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78695472107 : Int) * 1099511627776 = (78695472107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P02AtanRatio) = q11EdgeS001G037082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P02AtanUp_exact : rup q11EdgeS001G037082P02AtanRatio = q11EdgeS001G037082P02AtanUp := by
  have hBridge1 : q11EdgeS001G037082P02AtanRatio = N3.frac (10647044418750000000) (148757594640290486461) := rfl
  have hInt2 : 0 < (148757594640290486461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78695472108 : Int)-1) * 148757594640290486461 < (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143795599530913356672 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 ≤ (78695472108 : Int) * 148757594640290486461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4961995109377129788 rfl
  have hBridge5 : (rup q11EdgeS001G037082P02AtanRatio) = N3.frac (78695472108) 1099511627776 := root129_rup_cert (78695472108 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P02AtanUp = N3.frac (19673868027) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78695472108 : Int) * 274877906944 = (19673868027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P02AtanRatio) = q11EdgeS001G037082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P02AtanH0 : Rat := ((1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G037082P02AtanH1 : Rat := ((351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G037082P02AtanH2 : Rat := ((174280360560069341321525481582943408346011950442686647326111635681591016459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G037082P02AtanH3 : Rat := ((144114590867764925330188581411984523348193430250639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G037082P02AtanH4 : Rat := ((13242447219789628386592895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P02AtanP1 : Rat := ((6192977330143615019449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082P02AtanP2 : Rat := ((38352968211672738019410957456151336648263601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082P02AtanP3 : Rat := ((237519062678607970208887418499020483306483550634593053529693775849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082P02AtanP4 : Rat := ((1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082P02AtanP5 : Rat := ((9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082P02AtanP6 : Rat := ((56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082P02AtanH6_exact : hsum (-q11EdgeS001G037082P02AtanDown ^ 2) 6 0 = q11EdgeS001G037082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge8 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (-6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P02AtanH5_exact : hsum (-q11EdgeS001G037082P02AtanDown ^ 2) 5 1 = q11EdgeS001G037082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge8 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (-6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6192977330143615019449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH6)) = q11EdgeS001G037082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P02AtanDown ^ 2) 5 0 q11EdgeS001G037082P02AtanH6 q11EdgeS001G037082P02AtanH5 q11EdgeS001G037082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97eae37199640a78 : q11EdgeS001G037082P02AtanH4 = N3.frac (13242447219789628386592895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanH4_exact : hsum (-q11EdgeS001G037082P02AtanDown ^ 2) 4 2 = q11EdgeS001G037082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge8 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (-6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P02AtanH4 = N3.frac (13242447219789628386592895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97eae37199640a78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6192977330143615019449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6192977330143615019449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH5) = N3.frac (-6192977330143615019449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6192977330143615019449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242447219789628386592895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH5)) = N3.frac (13242447219789628386592895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242447219789628386592895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242447219789628386592895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH5)) = q11EdgeS001G037082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P02AtanDown ^ 2) 4 1 q11EdgeS001G037082P02AtanH5 q11EdgeS001G037082P02AtanH4 q11EdgeS001G037082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9d3a9a8e6150fb9 : q11EdgeS001G037082P02AtanH3 = N3.frac (144114590867764925330188581411984523348193430250639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanH3_exact : hsum (-q11EdgeS001G037082P02AtanDown ^ 2) 3 3 = q11EdgeS001G037082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge8 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (-6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P02AtanH3 = N3.frac (144114590867764925330188581411984523348193430250639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9d3a9a8e6150fb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P02AtanH4 = N3.frac (13242447219789628386592895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97eae37199640a78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6192977330143615019449 : Int) * (13242447219789628386592895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-82010175427780510282316718132499371106270214855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH4) = N3.frac (-82010175427780510282316718132499371106270214855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-82010175427780510282316718132499371106270214855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144114590867764925330188581411984523348193430250639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH4)) = N3.frac (144114590867764925330188581411984523348193430250639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144114590867764925330188581411984523348193430250639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144114590867764925330188581411984523348193430250639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH4)) = q11EdgeS001G037082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P02AtanDown ^ 2) 3 2 q11EdgeS001G037082P02AtanH4 q11EdgeS001G037082P02AtanH3 q11EdgeS001G037082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4d582d7b7e895ebb : q11EdgeS001G037082P02AtanH2 = N3.frac (174280360560069341321525481582943408346011950442686647326111635681591016459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanH2_exact : hsum (-q11EdgeS001G037082P02AtanDown ^ 2) 2 4 = q11EdgeS001G037082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge8 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (-6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P02AtanH2 = N3.frac (174280360560069341321525481582943408346011950442686647326111635681591016459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d582d7b7e895ebb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P02AtanH3 = N3.frac (144114590867764925330188581411984523348193430250639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9d3a9a8e6150fb9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6192977330143615019449 : Int) * (144114590867764925330188581411984523348193430250639 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-127499770598141461444194198121104944181791069599925905585475649275668273 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH3) = N3.frac (-127499770598141461444194198121104944181791069599925905585475649275668273) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-127499770598141461444194198121104944181791069599925905585475649275668273 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174280360560069341321525481582943408346011950442686647326111635681591016459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH3)) = N3.frac (174280360560069341321525481582943408346011950442686647326111635681591016459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174280360560069341321525481582943408346011950442686647326111635681591016459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174280360560069341321525481582943408346011950442686647326111635681591016459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH3)) = q11EdgeS001G037082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P02AtanDown ^ 2) 2 3 q11EdgeS001G037082P02AtanH3 q11EdgeS001G037082P02AtanH2 q11EdgeS001G037082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_01c42860ab8f82d3 : q11EdgeS001G037082P02AtanH1 = N3.frac (351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanH1_exact : hsum (-q11EdgeS001G037082P02AtanDown ^ 2) 1 5 = q11EdgeS001G037082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge8 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (-6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P02AtanH1 = N3.frac (351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01c42860ab8f82d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P02AtanH2 = N3.frac (174280360560069341321525481582943408346011950442686647326111635681591016459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d582d7b7e895ebb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6192977330143615019449 : Int) * (174280360560069341321525481582943408346011950442686647326111635681591016459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1079314322037764811403652639447180543959668313896920726368727343840864389666200770670022964111091 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH2) = N3.frac (-1079314322037764811403652639447180543959668313896920726368727343840864389666200770670022964111091) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1079314322037764811403652639447180543959668313896920726368727343840864389666200770670022964111091 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH2)) = N3.frac (351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH2)) = q11EdgeS001G037082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P02AtanDown ^ 2) 1 4 q11EdgeS001G037082P02AtanH2 q11EdgeS001G037082P02AtanH1 q11EdgeS001G037082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_42fd3705321a256b : q11EdgeS001G037082P02AtanH0 = N3.frac (1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanH0_exact : hsum (-q11EdgeS001G037082P02AtanDown ^ 2) 0 6 = q11EdgeS001G037082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge8 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (-6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P02AtanH0 = N3.frac (1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42fd3705321a256b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P02AtanH1 = N3.frac (351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01c42860ab8f82d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6192977330143615019449 : Int) * (351358546604912398783774928878528918365486577874950786314893137946825390364139489983118721380423949 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2175955513876431316808074573437364995543407553568418082685666954943783609038106274788169234253626357798801767563500384101 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH1) = N3.frac (-2175955513876431316808074573437364995543407553568418082685666954943783609038106274788169234253626357798801767563500384101) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2175955513876431316808074573437364995543407553568418082685666954943783609038106274788169234253626357798801767563500384101 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH1)) = N3.frac (1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P02AtanDown ^ 2)) * q11EdgeS001G037082P02AtanH1)) = q11EdgeS001G037082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P02AtanDown ^ 2) 0 5 q11EdgeS001G037082P02AtanH1 q11EdgeS001G037082P02AtanH0 q11EdgeS001G037082P02AtanH1_exact hBridge33
theorem q11EdgeS001G037082P02AtanP0_exact : (q11EdgeS001G037082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c57a2a57497f8b22 : q11EdgeS001G037082P02AtanP1 = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanP1_exact : (q11EdgeS001G037082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P02AtanP1 = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c57a2a57497f8b22
  have hBridge2 : q11EdgeS001G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge10 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6192977330143615019449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P02AtanP0 * (q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6192977330143615019449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6192977330143615019449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P02AtanP0 * (q11EdgeS001G037082P02AtanDown ^ 2)) = q11EdgeS001G037082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02AtanDown ^ 2) 0 q11EdgeS001G037082P02AtanP0 q11EdgeS001G037082P02AtanP1 q11EdgeS001G037082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6efd952b7a440486 : q11EdgeS001G037082P02AtanP2 = N3.frac (38352968211672738019410957456151336648263601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanP2_exact : (q11EdgeS001G037082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P02AtanP2 = N3.frac (38352968211672738019410957456151336648263601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6efd952b7a440486
  have hBridge2 : q11EdgeS001G037082P02AtanP1 = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c57a2a57497f8b22
  have hBridge3 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge10 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6192977330143615019449 : Int) * (6192977330143615019449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38352968211672738019410957456151336648263601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P02AtanP1 * (q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (38352968211672738019410957456151336648263601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38352968211672738019410957456151336648263601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38352968211672738019410957456151336648263601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P02AtanP1 * (q11EdgeS001G037082P02AtanDown ^ 2)) = q11EdgeS001G037082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02AtanDown ^ 2) 1 q11EdgeS001G037082P02AtanP1 q11EdgeS001G037082P02AtanP2 q11EdgeS001G037082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29e7ff6dad501d9e : q11EdgeS001G037082P02AtanP3 = N3.frac (237519062678607970208887418499020483306483550634593053529693775849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanP3_exact : (q11EdgeS001G037082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P02AtanP3 = N3.frac (237519062678607970208887418499020483306483550634593053529693775849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29e7ff6dad501d9e
  have hBridge2 : q11EdgeS001G037082P02AtanP2 = N3.frac (38352968211672738019410957456151336648263601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6efd952b7a440486
  have hBridge3 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge10 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38352968211672738019410957456151336648263601 : Int) * (6192977330143615019449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (237519062678607970208887418499020483306483550634593053529693775849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P02AtanP2 * (q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (237519062678607970208887418499020483306483550634593053529693775849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237519062678607970208887418499020483306483550634593053529693775849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (237519062678607970208887418499020483306483550634593053529693775849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P02AtanP2 * (q11EdgeS001G037082P02AtanDown ^ 2)) = q11EdgeS001G037082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02AtanDown ^ 2) 2 q11EdgeS001G037082P02AtanP2 q11EdgeS001G037082P02AtanP3 q11EdgeS001G037082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fad3c76433889deb : q11EdgeS001G037082P02AtanP4 = N3.frac (1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanP4_exact : (q11EdgeS001G037082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P02AtanP4 = N3.frac (1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fad3c76433889deb
  have hBridge2 : q11EdgeS001G037082P02AtanP3 = N3.frac (237519062678607970208887418499020483306483550634593053529693775849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29e7ff6dad501d9e
  have hBridge3 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge10 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237519062678607970208887418499020483306483550634593053529693775849 : Int) * (6192977330143615019449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P02AtanP3 * (q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P02AtanP3 * (q11EdgeS001G037082P02AtanDown ^ 2)) = q11EdgeS001G037082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02AtanDown ^ 2) 3 q11EdgeS001G037082P02AtanP3 q11EdgeS001G037082P02AtanP4 q11EdgeS001G037082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e4f2011a9a00e04 : q11EdgeS001G037082P02AtanP5 = N3.frac (9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanP5_exact : (q11EdgeS001G037082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P02AtanP5 = N3.frac (9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e4f2011a9a00e04
  have hBridge2 : q11EdgeS001G037082P02AtanP4 = N3.frac (1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fad3c76433889deb
  have hBridge3 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge10 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1470950170645579540267051680964452259523084300195451909237055693349825772887568381487201 : Int) * (6192977330143615019449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P02AtanP4 * (q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P02AtanP4 * (q11EdgeS001G037082P02AtanDown ^ 2)) = q11EdgeS001G037082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02AtanDown ^ 2) 4 q11EdgeS001G037082P02AtanP4 q11EdgeS001G037082P02AtanP5 q11EdgeS001G037082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_324333fdec781eef : q11EdgeS001G037082P02AtanP6 = N3.frac (56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanP6_exact : (q11EdgeS001G037082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P02AtanP6 = N3.frac (56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_324333fdec781eef
  have hBridge2 : q11EdgeS001G037082P02AtanP5 = N3.frac (9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e4f2011a9a00e04
  have hBridge3 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78695472107 : Int) * (78695472107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6192977330143615019449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P02AtanDown ^ 2) = (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanDown) := pow_two q11EdgeS001G037082P02AtanDown
  have hBridge10 : (q11EdgeS001G037082P02AtanDown ^ 2) = N3.frac (6192977330143615019449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9109561060578956094951447980712574484909335637118387990247339885309326707094371033709037068150931823159572249 : Int) * (6192977330143615019449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P02AtanP5 * (q11EdgeS001G037082P02AtanDown ^ 2)) = N3.frac (56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P02AtanP5 * (q11EdgeS001G037082P02AtanDown ^ 2)) = q11EdgeS001G037082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P02AtanDown ^ 2) 5 q11EdgeS001G037082P02AtanP5 q11EdgeS001G037082P02AtanP6 q11EdgeS001G037082P02AtanP5_exact hBridge19
def q11EdgeS001G037082P02AtanSeries : QI := ⟨((1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Rat) / (6435 * 2 ^ 520)), ((1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G037082P02AtanShifted : QI := ⟨((1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Rat) / (6435 * 2 ^ 520)), ((1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G037082P02AtanPositive : QI := ⟨((631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151 : Rat) / (122737884521484375 * 2 ^ 520)), ((631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G037082P02AtanValue : QI := ⟨((412136830149 : Rat) / 274877906944), ((824273660299 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b02c824f6a4812ba : q11EdgeS001G037082P02AtanSeries.lo = N3.frac (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de08d9ed653ef9f6 : q11EdgeS001G037082P02AtanSeries.hi = N3.frac (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanSeries_exact : atser q11EdgeS001G037082P02AtanRatio = q11EdgeS001G037082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P02AtanRatio q11EdgeS001G037082P02AtanDown q11EdgeS001G037082P02AtanUp q11EdgeS001G037082P02AtanH0 q11EdgeS001G037082P02AtanP6 q11EdgeS001G037082P02AtanSeries
    q11EdgeS001G037082P02AtanDown_exact q11EdgeS001G037082P02AtanUp_exact q11EdgeS001G037082P02AtanH0_exact q11EdgeS001G037082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P02AtanDown = N3.frac (78695472107) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P02AtanUp = N3.frac (19673868027) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G037082P02AtanH0 = N3.frac (1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42fd3705321a256b
  have hBridge7 : q11EdgeS001G037082P02AtanP6 = N3.frac (56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_324333fdec781eef
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78695472107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78695472107 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (78695472107 : Int) * (1276037734139143320562871915568053512797660959896897220768490714532676789289298285066886280639414600202973268358946508837019 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (100418391914426434840230846371399414276651695604409120832832582129994765811562289546084083927400025795081639378608100650088657723529033 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanH0) = N3.frac (100418391914426434840230846371399414276651695604409120832832582129994765811562289546084083927400025795081639378608100650088657723529033) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78695472107 : Int) * (56415305135724501559986544642003820323440690867564398744272463100060360074548202366789185601472931392352357922804650167170655670801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4439629071716301361750399111170121942850766606437223772406119445898986816262984499982649738649959090502389656029753806440471220450421469847707 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanP6) = N3.frac (4439629071716301361750399111170121942850766606437223772406119445898986816262984499982649738649959090502389656029753806440471220450421469847707) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4439629071716301361750399111170121942850766606437223772406119445898986816262984499982649738649959090502389656029753806440471220450421469847707 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4439629071716301361750399111170121942850766606437223772406119445898986816262984499982649738649959090502389656029753806440471220450421469847707 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanP6) / (13 : Rat)) = N3.frac (4439629071716301361750399111170121942850766606437223772406119445898986816262984499982649738649959090502389656029753806440471220450421469847707) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((100418391914426434840230846371399414276651695604409120832832582129994765811562289546084083927400025795081639378608100650088657723529033 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4439629071716301361750399111170121942850766606437223772406119445898986816262984499982649738649959090502389656029753806440471220450421469847707 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanH0) - ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanP6) / (13 : Rat))) = N3.frac (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((100418391914426434840230846371399414276651695604409120832832582129994765811562289546084083927400025795081639378608100650088657723529033 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4439629071716301361750399111170121942850766606437223772406119445898986816262984499982649738649959090502389656029753806440471220450421469847707 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1578179027743905574644489567407380681110355503177699359616657929542781133972254472958763956834742045513263555834983342308832398468808855805452386325562119916469 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanH0) + ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanP6) / (13 : Rat))) = N3.frac (1578179027743905574644489567407380681110355503177699359616657929542781133972254472958763956834742045513263555834983342308832398468808855805452386325562119916469) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19673868027 : Int) * 1099511627776 - (78695472107 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082P02AtanUp - q11EdgeS001G037082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1578179027743905574644489567407380681110355503177699359616657929542781133972254472958763956834742045513263555834983342308832398468808855805452386325562119916469 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanH0) + ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P02AtanUp - q11EdgeS001G037082P02AtanDown)) = N3.frac (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P02AtanSeries.lo = N3.frac (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b02c824f6a4812ba
  have hBridge52 : q11EdgeS001G037082P02AtanSeries.hi = N3.frac (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de08d9ed653ef9f6
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanH0) - ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanP6) / (13 : Rat))) = q11EdgeS001G037082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanH0) + ((q11EdgeS001G037082P02AtanDown * q11EdgeS001G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P02AtanUp - q11EdgeS001G037082P02AtanDown)) = q11EdgeS001G037082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58a34d58e0394ee1 : q11EdgeS001G037082P02AtanShifted.lo = N3.frac (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc178ac36af2391f : q11EdgeS001G037082P02AtanShifted.hi = N3.frac (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanShifted_exact : atanS q11EdgeS001G037082P02AtanReduced = q11EdgeS001G037082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P02AtanReduced q11EdgeS001G037082P02AtanRatio q11EdgeS001G037082P02AtanIndex q11EdgeS001G037082P02AtanSeries q11EdgeS001G037082P02AtanShifted
    q11EdgeS001G037082P02AtanIndex_exact q11EdgeS001G037082P02AtanRatio_exact q11EdgeS001G037082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P02AtanSeries.lo = N3.frac (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b02c824f6a4812ba
  have hBridge5 : q11EdgeS001G037082P02AtanSeries.hi = N3.frac (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de08d9ed653ef9f6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P02AtanSeries.lo) = N3.frac (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P02AtanSeries.hi) = N3.frac (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P02AtanShifted.lo = N3.frac (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58a34d58e0394ee1
  have hBridge17 : q11EdgeS001G037082P02AtanShifted.hi = N3.frac (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc178ac36af2391f
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P02AtanSeries.lo) = q11EdgeS001G037082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P02AtanSeries.hi) = q11EdgeS001G037082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_06c19737b95c781a : q11EdgeS001G037082P02AtanPositive.lo = N3.frac (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4452e6065ea338a6 : q11EdgeS001G037082P02AtanPositive.hi = N3.frac (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P02AtanPositive_exact : atanP q11EdgeS001G037082P02AtanMagnitude = q11EdgeS001G037082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P02AtanMagnitude q11EdgeS001G037082P02AtanReduced q11EdgeS001G037082P02AtanShifted q11EdgeS001G037082P02AtanPositive
    q11EdgeS001G037082P02AtanReduced_exact q11EdgeS001G037082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P02AtanMagnitude = N3.frac (148757594640290486461) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (1 : Int) * 10647044418750000000 < (148757594640290486461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138110550221540486460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P02AtanShifted.lo = N3.frac (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58a34d58e0394ee1
  have hBridge24 : q11EdgeS001G037082P02AtanShifted.hi = N3.frac (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc178ac36af2391f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1578179027763994026565772977416321259284074528355191588664707018898559809007443740098069148600216215286477126669396828610598650087141063528948606441508097199029 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P02AtanShifted.hi) = N3.frac (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1578179027743901179411708568269032548215235444756975937357717556691246451914003032961815856480087062690022292375483744943072929012540479738944140408306970686539 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P02AtanShifted.lo) = N3.frac (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P02AtanPositive.lo = N3.frac (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06c19737b95c781a
  have hBridge46 : q11EdgeS001G037082P02AtanPositive.hi = N3.frac (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4452e6065ea338a6
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P02AtanShifted.hi) = q11EdgeS001G037082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P02AtanShifted.lo) = q11EdgeS001G037082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P02AtanValue_exact : atanI q11EdgeS001G037082P02AtanArgument = q11EdgeS001G037082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P02AtanArgument q11EdgeS001G037082P02AtanMagnitude q11EdgeS001G037082P02AtanPositive q11EdgeS001G037082P02AtanValue
    q11EdgeS001G037082P02AtanMagnitude_exact q11EdgeS001G037082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P02AtanArgument = N3.frac (148757594640290486461) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (0 : Int) * 10647044418750000000 ≤ (148757594640290486461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148757594640290486461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P02AtanPositive.lo = N3.frac (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06c19737b95c781a
  have hBridge10 : q11EdgeS001G037082P02AtanPositive.hi = N3.frac (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4452e6065ea338a6
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1648547320596 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1932291817624964369214617994111208633551479583280915499396123493482022133208537104806686842534148723622345836579401382140489453119042086651774350214882148587535535676850176 rfl
  have hInt13 : (631652137560909767430095521865331463701367644513071597243675349855261512177635386385701675038888269935933784779928671327233490392655108239401005889271122404667405896678781151 : Int) * 1099511627776 < ((1648547320596 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 419353079418608494301482895987600802256730351742461522907103475580490397464073078108670174039809716301696770410637579756745771464336407999311607150537809051412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P02AtanPositive.lo) = N3.frac (1648547320596) 1099511627776 := root129_rdn_cert (1648547320596 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1648547320598 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2024468845837164849902751837644639961664604901214200064639421692012229838579549184142707860036915396070355245330715067798420308845666870654947008578059363696921888300204031 rfl
  have hInt17 : (631652137561293008077688101544909098414704787699706377453976014806554862070577321696750196425664983199158892211589404241599697047854369563209230872775352293961549281233325857 : Int) * 1099511627776 ≤ (1648547320598 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 419260902390396293820794762144067370928617226424528238341860177381960189758702066029334153022306949629248761001886266071087840608609783215308434492174631836303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G037082P02AtanPositive.hi) = N3.frac (1648547320598) 1099511627776 := root129_rup_cert (1648547320598 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P02AtanValue.lo = N3.frac (412136830149) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G037082P02AtanValue.hi = N3.frac (824273660299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648547320596 : Int) * 274877906944 = (412136830149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P02AtanPositive.lo) = q11EdgeS001G037082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648547320598 : Int) * 549755813888 = (824273660299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P02AtanPositive.hi) = q11EdgeS001G037082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P02 : EV := ⟨⟨((-65104674043 : Rat) / 137438953472), ((-520837392341 : Rat) / 1099511627776)⟩, ⟨((1414032214471 : Rat) / 2199023255552), ((1414032214473 : Rat) / 2199023255552)⟩, ⟨((412136830149 : Rat) / 274877906944), ((824273660299 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G037082P02AtU_exact : edge q11EdgeS001G037082P02U q11EdgeS001G037082Y = q11EdgeS001G037082P02 := by
  refine q11Edge082_exact q11EdgeS001G037082P02U q11EdgeS001G037082Y q11EdgeS001G037082P02LogArgument q11EdgeS001G037082P02AtanArgument q11EdgeS001G037082P02LogValue q11EdgeS001G037082P02AtanValue q11EdgeS001G037082P02
    q11EdgeS001G037082P02LogArgument_exact q11EdgeS001G037082P02AtanArgument_exact q11EdgeS001G037082P02LogValue_exact q11EdgeS001G037082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P02U = N3.frac (148757594640290486461) (78401692340371445000) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (78401692340371445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78401692340371444999 rfl
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (148757594640290486461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148757594640290486461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P02LogValue.lo = N3.frac (1414032214471) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G037082P02LogValue.hi = N3.frac (1414032214473) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1414032214471 : Int) * (2199023255552 : Int) = (1414032214471 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.lo) = N3.frac (1414032214471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1414032214473 : Int) * (2199023255552 : Int) = (1414032214473 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.hi) = N3.frac (1414032214473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P02AtanValue.lo = N3.frac (412136830149) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G037082P02AtanValue.hi = N3.frac (824273660299) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1414032214471 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784991041081 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.lo) - (1 : Rat)) = N3.frac (-784991041081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148757594640290486461 : Int) * (-784991041081 : Int) * (172407144731109917064838512640000 : Int) = (-116773379085387014675280325304341 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.lo) - (1 : Rat))) = N3.frac (-116773379085387014675280325304341) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (412136830149 : Int) * (269386163642359245413810176 : Int) = (54850489214990339761171875 : Int) * 15680338468074289 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P02AtanValue.lo) = N3.frac (54850489214990339761171875) (269386163642359245413810176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116773379085387014675280325304341 : Int) * 269386163642359245413810176 + (54850489214990339761171875 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (-81669065987793197228130325304341 : Int) * 172407144731109917064838512640000 * 269386163642359245413810176 := rfl
  have hBridge57 : ((q11EdgeS001G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P02AtanValue.lo)) = N3.frac (-81669065987793197228130325304341) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1414032214473 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784991041079 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.hi) - (1 : Rat)) = N3.frac (-784991041079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148757594640290486461 : Int) * (-784991041079 : Int) * (172407144731109917064838512640000 : Int) = (-116773379085089499485999744331419 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.hi) - (1 : Rat))) = N3.frac (-116773379085089499485999744331419) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (824273660299 : Int) * (538772327284718490827620352 : Int) = (109700978430113767577578125 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P02AtanValue.hi) = N3.frac (109700978430113767577578125) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4205052310514876025971671040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-116773379085089499485999744331419 : Int) * 538772327284718490827620352 + (109700978430113767577578125 : Int) * 172407144731109917064838512640000) * (4205052310514876025971671040000 : Int) = (-1991928438718368142955481569059 : Int) * 172407144731109917064838512640000 * 538772327284718490827620352 := rfl
  have hBridge77 : ((q11EdgeS001G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P02AtanValue.hi)) = N3.frac (-1991928438718368142955481569059) (4205052310514876025971671040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-520837392344 : Int) * 172407144731109917064838512640000 ≤ (-81669065987793197228130325304341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41832626527612102436707719184384 rfl
  have hInt80 : (-81669065987793197228130325304341 : Int) * 1099511627776 < ((-520837392344 : Int)+1) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130574518203497814628130793455615 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P02AtanValue.lo))) = N3.frac (-520837392344) 1099511627776 := root129_rdn_cert (-520837392344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4205052310514876025971671040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-520837392341 : Int)-1) * 4205052310514876025971671040000 < (-1991928438718368142955481569059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730876675093203739811529097215 rfl
  have hInt84 : (-1991928438718368142955481569059 : Int) * 1099511627776 ≤ (-520837392341 : Int) * 4205052310514876025971671040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2474175635421672286160141942784 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P02AtanValue.hi))) = N3.frac (-520837392341) 1099511627776 := root129_rup_cert (-520837392341 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P02.g.lo = N3.frac (-65104674043) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-520837392344 : Int) * 137438953472 = (-65104674043 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P02AtanValue.lo))) = q11EdgeS001G037082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P02.g.hi = N3.frac (-520837392341) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-520837392341 : Int) * 1099511627776 = (-520837392341 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P02AtanValue.hi))) = q11EdgeS001G037082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P02.l.lo = N3.frac (1414032214471) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1414032214471 : Int) * 2199023255552 = (1414032214471 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.lo) = q11EdgeS001G037082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P02.l.hi = N3.frac (1414032214473) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1414032214473 : Int) * 2199023255552 = (1414032214473 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P02LogValue.hi) = q11EdgeS001G037082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P02.a.lo = N3.frac (412136830149) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412136830149 : Int) * 274877906944 = (412136830149 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G037082P02AtanValue.lo = q11EdgeS001G037082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P02.a.hi = N3.frac (824273660299) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (824273660299 : Int) * 549755813888 = (824273660299 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G037082P02AtanValue.hi = q11EdgeS001G037082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P02_exact : edge (q11EdgeS001G037082X - pinnedEdge 2) q11EdgeS001G037082Y = q11EdgeS001G037082P02 := by
  rw [q11EdgeS001G037082P02U_exact]
  exact q11EdgeS001G037082P02AtU_exact

end Li2Lean.P0.Q11Data
end
