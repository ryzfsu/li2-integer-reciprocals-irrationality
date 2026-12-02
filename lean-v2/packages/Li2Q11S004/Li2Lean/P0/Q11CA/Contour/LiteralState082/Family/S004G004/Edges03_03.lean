/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G004.Coordinates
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
def q11EdgeS004G004082P03U : Rat := ((134422316407339103031 : Rat) / 84251881569480001250)
def q11EdgeS004G004082P03LogArgument : Rat := ((20579513807573386994123565075099633386961 : Rat) / 7098379547997683918697174323700001562500)
def q11EdgeS004G004082P03AtanArgument : Rat := ((44807438802446367677 : Rat) / 16700481228125000000)
theorem q11EdgeS004G004082P03U_exact : q11EdgeS004G004082X - pinnedEdge 3 = q11EdgeS004G004082P03U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84251881569480001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 32 - (20 : Int) * 337007526277920005000) * (84251881569480001250 : Int) = (134422316407339103031 : Int) * 337007526277920005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G004082X - pinnedEdge 3) = N3.frac (134422316407339103031) (84251881569480001250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082P03U = N3.frac (134422316407339103031) (84251881569480001250) := rfl
  have hInt9 : (84251881569480001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (84251881569480001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (134422316407339103031 : Int) * 84251881569480001250 = (134422316407339103031 : Int) * 84251881569480001250 := rfl
  have hBridge12 : (q11EdgeS004G004082X - pinnedEdge 3) = q11EdgeS004G004082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082P03LogArgument_exact : q11EdgeS004G004082P03U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082P03LogArgument := by
  have hBridge1 : q11EdgeS004G004082P03U = N3.frac (134422316407339103031) (84251881569480001250) := rfl
  have hInt2 : (84251881569480001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (84251881569480001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7098379547997683918697174323700001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134422316407339103031 : Int) * (134422316407339103031 : Int) * (7098379547997683918697174323700001562500 : Int) = (18069359148314787419504424450099633386961 : Int) * 84251881569480001250 * 84251881569480001250 := rfl
  have hBridge6 : (q11EdgeS004G004082P03U * q11EdgeS004G004082P03U) = N3.frac (18069359148314787419504424450099633386961) (7098379547997683918697174323700001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03U ^ 2) = (q11EdgeS004G004082P03U * q11EdgeS004G004082P03U) := pow_two q11EdgeS004G004082P03U
  have hBridge8 : (q11EdgeS004G004082P03U ^ 2) = N3.frac (18069359148314787419504424450099633386961) (7098379547997683918697174323700001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt10 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40081154947500000 : Int) * (40081154947500000 : Int) * (4542962910718517707966191567168001 : Int) = (1606498981925503727756250000000000 : Int) * 67401505255584001 * 67401505255584001 := rfl
  have hBridge14 : (q11EdgeS004G004082Y * q11EdgeS004G004082Y) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G004082Y ^ 2) = (q11EdgeS004G004082Y * q11EdgeS004G004082Y) := pow_two q11EdgeS004G004082Y
  have hBridge16 : (q11EdgeS004G004082Y ^ 2) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := hBridge15.trans hBridge14
  have hInt17 : (7098379547997683918697174323700001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7098379547997683918697174323700001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((18069359148314787419504424450099633386961 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 7098379547997683918697174323700001562500) * (7098379547997683918697174323700001562500 : Int) = (20579513807573386994123565075099633386961 : Int) * 7098379547997683918697174323700001562500 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082P03U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (20579513807573386994123565075099633386961) (7098379547997683918697174323700001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082P03LogArgument = N3.frac (20579513807573386994123565075099633386961) (7098379547997683918697174323700001562500) := rfl
  have hInt23 : (7098379547997683918697174323700001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7098379547997683918697174323700001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20579513807573386994123565075099633386961 : Int) * 7098379547997683918697174323700001562500 = (20579513807573386994123565075099633386961 : Int) * 7098379547997683918697174323700001562500 := rfl
  have hBridge26 : ((q11EdgeS004G004082P03U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082P03AtanArgument_exact : q11EdgeS004G004082P03U / q11EdgeS004G004082Y = q11EdgeS004G004082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G004082P03U = N3.frac (134422316407339103031) (84251881569480001250) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (84251881569480001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16700481228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (134422316407339103031 : Int) * 67401505255584001 * (16700481228125000000 : Int) = (44807438802446367677 : Int) * 84251881569480001250 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082P03U / q11EdgeS004G004082Y) = N3.frac (44807438802446367677) (16700481228125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082P03AtanArgument = N3.frac (44807438802446367677) (16700481228125000000) := rfl
  have hInt10 : (16700481228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16700481228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44807438802446367677 : Int) * 16700481228125000000 = (44807438802446367677 : Int) * 16700481228125000000 := rfl
  have hBridge13 : (q11EdgeS004G004082P03U / q11EdgeS004G004082Y) = q11EdgeS004G004082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082P03LogK : Int := 2
def q11EdgeS004G004082P03LogDown : Rat := ((796921838723 : Rat) / 1099511627776)
def q11EdgeS004G004082P03LogUp : Rat := ((199230459681 : Rat) / 274877906944)
def q11EdgeS004G004082P03LogY : Rat := ((-302589789053 : Rat) / 1896433466499)
theorem q11EdgeS004G004082P03LogK_exact : logRed q11EdgeS004G004082P03LogArgument = q11EdgeS004G004082P03LogK := by
  have hBridge1 : q11EdgeS004G004082P03LogArgument = N3.frac (20579513807573386994123565075099633386961) (7098379547997683918697174323700001562500) := rfl
  have hInt2 : (7098379547997683918697174323700001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2684203091250511752661692145753076391141 : Int) * 20579513807573386994123565075099633386961 + (-7782000695398585693960635757791698972573 : Int) * 7098379547997683918697174323700001562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082P03LogArgument.num = (20579513807573386994123565075099633386961 : Int) ∧ q11EdgeS004G004082P03LogArgument.den = (7098379547997683918697174323700001562500 : Nat) := N3.canonical hInt2 (2684203091250511752661692145753076391141) (-7782000695398585693960635757791698972573) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 20579513807573386994123565075099633386961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (20579513807573386994123565075099633386961 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 20579513807573386994123565075099633386961 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7098379547997683918697174323700001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7098379547997683918697174323700001562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7098379547997683918697174323700001562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7098379547997683918697174323700001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14196759095995367837394348647400003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20579513807573386994123565075099633386961 : Int) * 1 * (14196759095995367837394348647400003125000 : Int) = (20579513807573386994123565075099633386961 : Int) * 7098379547997683918697174323700001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082P03LogArgument / pow2z (1 : Int)) = N3.frac (20579513807573386994123565075099633386961) (14196759095995367837394348647400003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (14196759095995367837394348647400003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14196759095995367837394348647400003124999 rfl
  have hInt41 : (4 : Int) * 14196759095995367837394348647400003125000 < (20579513807573386994123565075099633386961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4951505038738689632793300635698887660882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G004082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G004082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20579513807573386994123565075099633386961 : Int) - (Nat.log2 7098379547997683918697174323700001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G004082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G004082P03LogDown_exact : rdn (q11EdgeS004G004082P03LogArgument / pow2z q11EdgeS004G004082P03LogK) = q11EdgeS004G004082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogArgument = N3.frac (20579513807573386994123565075099633386961) (7098379547997683918697174323700001562500) := rfl
  have hInt10 : (7098379547997683918697174323700001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20579513807573386994123565075099633386961 : Int) * 1 * (28393518191990735674788697294800006250000 : Int) = (20579513807573386994123565075099633386961 : Int) * 7098379547997683918697174323700001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P03LogArgument / pow2z q11EdgeS004G004082P03LogK) = N3.frac (20579513807573386994123565075099633386961) (28393518191990735674788697294800006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28393518191990735674788697294800006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (796921838723 : Int) * 28393518191990735674788697294800006250000 ≤ (20579513807573386994123565075099633386961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27474764752307979533184623376433185078736 rfl
  have hInt18 : (20579513807573386994123565075099633386961 : Int) * 1099511627776 < ((796921838723 : Int)+1) * 28393518191990735674788697294800006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918753439682756141604073918366821171263 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082P03LogArgument / pow2z q11EdgeS004G004082P03LogK)) = N3.frac (796921838723) 1099511627776 := root129_rdn_cert (796921838723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P03LogDown = N3.frac (796921838723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (796921838723 : Int) * 1099511627776 = (796921838723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082P03LogArgument / pow2z q11EdgeS004G004082P03LogK)) = q11EdgeS004G004082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P03LogUp_exact : rup (q11EdgeS004G004082P03LogArgument / pow2z q11EdgeS004G004082P03LogK) = q11EdgeS004G004082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogArgument = N3.frac (20579513807573386994123565075099633386961) (7098379547997683918697174323700001562500) := rfl
  have hInt10 : (7098379547997683918697174323700001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28393518191990735674788697294800006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20579513807573386994123565075099633386961 : Int) * 1 * (28393518191990735674788697294800006250000 : Int) = (20579513807573386994123565075099633386961 : Int) * 7098379547997683918697174323700001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P03LogArgument / pow2z q11EdgeS004G004082P03LogK) = N3.frac (20579513807573386994123565075099633386961) (28393518191990735674788697294800006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28393518191990735674788697294800006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((796921838724 : Int)-1) * 28393518191990735674788697294800006250000 < (20579513807573386994123565075099633386961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27474764752307979533184623376433185078735 rfl
  have hInt18 : (20579513807573386994123565075099633386961 : Int) * 1099511627776 ≤ (796921838724 : Int) * 28393518191990735674788697294800006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 918753439682756141604073918366821171264 rfl
  have hBridge19 : (rup (q11EdgeS004G004082P03LogArgument / pow2z q11EdgeS004G004082P03LogK)) = N3.frac (796921838724) 1099511627776 := root129_rup_cert (796921838724 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082P03LogUp = N3.frac (199230459681) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (796921838724 : Int) * 274877906944 = (199230459681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082P03LogArgument / pow2z q11EdgeS004G004082P03LogK)) = q11EdgeS004G004082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082P03LogY_exact : logCoordinate q11EdgeS004G004082P03LogDown = q11EdgeS004G004082P03LogY := by
  have hBridge1 : q11EdgeS004G004082P03LogDown = N3.frac (796921838723) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((796921838723 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-302589789053 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082P03LogDown - (1 : Rat)) = N3.frac (-302589789053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((796921838723 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1896433466499 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082P03LogDown + (1 : Rat)) = N3.frac (1896433466499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-302589789053 : Int) * 1099511627776 * (1896433466499 : Int) = (-302589789053 : Int) * 1099511627776 * (1896433466499 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082P03LogDown - (1 : Rat)) / (q11EdgeS004G004082P03LogDown + (1 : Rat))) = N3.frac (-302589789053) (1896433466499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082P03LogDown = ((q11EdgeS004G004082P03LogDown - (1 : Rat)) / (q11EdgeS004G004082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082P03LogDown = N3.frac (-302589789053) (1896433466499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt23 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-302589789053 : Int) * 1896433466499 = (-302589789053 : Int) * 1896433466499 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082P03LogDown = q11EdgeS004G004082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082P03LogH0 : Rat := ((233648846443772128226677721734155144975724692014695792994911230295153678462739752398172351784884081050416967755056045630627052 : Rat) / 231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385)
def q11EdgeS004G004082P03LogH1 : Rat := ((21804458638774098815771220679154488127492269301575861876716885114397366440899712997536884164991360363 : Rat) / 64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385)
def q11EdgeS004G004082P03LogH2 : Rat := ((3648376905221955270184501112635512133085115057935315434091307645555469235552 : Rat) / 17909620936670166309100922770783034669434222076860030167615544082807186135385)
def q11EdgeS004G004082P03LogH3 : Rat := ((145155737478299620470138901030778006240812181770855 : Rat) / 995958329591760922188998352483603126666045971818077)
def q11EdgeS004G004082P03LogH4 : Rat := ((4487233782820422517357588 : Rat) / 39561058821431551308487011)
def q11EdgeS004G004082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P03LogP1 : Rat := ((91560580439139038636809 : Rat) / 3596459892857413755317001)
def q11EdgeS004G004082P03LogP2 : Rat := ((8383339890352050349300378033300827705009702481 : Rat) / 12934523760931960028428550032254586060597999634001)
def q11EdgeS004G004082P03LogP3 : Rat := ((767583466379221954185956370902813912618439142777774298172076905223129 : Rat) / 46518495939403029374288111092942947193335641758078000435365049565732951001)
def q11EdgeS004G004082P03LogP4 : Rat := ((70280387717167927573280524965743672722851190285963276951340366400417404321184166348137555361 : Rat) / 167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001)
def q11EdgeS004G004082P03LogP5 : Rat := ((6434913092871633303146880589334045833439291453283138298664357703587899525495057676797221147957336320892411209883049 : Rat) / 601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001)
def q11EdgeS004G004082P03LogP6 : Rat := ((589184377858742160098508489941342497100972749409310120188942861838180905211682578951668921569468328886777226984109843988053720521276550641 : Rat) / 2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001)
theorem q11EdgeS004G004082P03LogH6_exact : hsum (q11EdgeS004G004082P03LogY ^ 2) 6 0 = q11EdgeS004G004082P03LogH6 := by
  have hBridge1 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt2 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge6 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge8 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082P03LogH5_exact : hsum (q11EdgeS004G004082P03LogY ^ 2) 5 1 = q11EdgeS004G004082P03LogH5 := by
  have hBridge1 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt2 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge6 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge8 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91560580439139038636809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3596459892857413755317001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH6)) = q11EdgeS004G004082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 5 0 q11EdgeS004G004082P03LogH6 q11EdgeS004G004082P03LogH5 q11EdgeS004G004082P03LogH6_exact hBridge32
theorem q11EdgeS004G004082P03LogH4_exact : hsum (q11EdgeS004G004082P03LogY ^ 2) 4 2 = q11EdgeS004G004082P03LogH4 := by
  have hBridge1 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt2 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge6 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge8 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogH4 = N3.frac (4487233782820422517357588) (39561058821431551308487011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39561058821431551308487011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91560580439139038636809 : Int) * (1 : Int) * (39561058821431551308487011 : Int) = (91560580439139038636809 : Int) * 3596459892857413755317001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH5) = N3.frac (91560580439139038636809) (39561058821431551308487011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39561058821431551308487011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39561058821431551308487011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39561058821431551308487011 + (91560580439139038636809 : Int) * 9) * (39561058821431551308487011 : Int) = (4487233782820422517357588 : Int) * 9 * 39561058821431551308487011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH5)) = N3.frac (4487233782820422517357588) (39561058821431551308487011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39561058821431551308487011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39561058821431551308487011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4487233782820422517357588 : Int) * 39561058821431551308487011 = (4487233782820422517357588 : Int) * 39561058821431551308487011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH5)) = q11EdgeS004G004082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 4 1 q11EdgeS004G004082P03LogH5 q11EdgeS004G004082P03LogH4 q11EdgeS004G004082P03LogH5_exact hBridge32
theorem q11EdgeS004G004082P03LogH3_exact : hsum (q11EdgeS004G004082P03LogY ^ 2) 3 3 = q11EdgeS004G004082P03LogH3 := by
  have hBridge1 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt2 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge6 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge8 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogH3 = N3.frac (145155737478299620470138901030778006240812181770855) (995958329591760922188998352483603126666045971818077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P03LogH4 = N3.frac (4487233782820422517357588) (39561058821431551308487011) := rfl
  have hInt19 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39561058821431551308487011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142279761370251560312714050354800446666577995974011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91560580439139038636809 : Int) * (4487233782820422517357588 : Int) * (142279761370251560312714050354800446666577995974011 : Int) = (410853729721151451060692953711079939176312256692 : Int) * 3596459892857413755317001 * 39561058821431551308487011 := rfl
  have hBridge23 : ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH4) = N3.frac (410853729721151451060692953711079939176312256692) (142279761370251560312714050354800446666577995974011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142279761370251560312714050354800446666577995974011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (995958329591760922188998352483603126666045971818077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142279761370251560312714050354800446666577995974011 + (410853729721151451060692953711079939176312256692 : Int) * 7) * (995958329591760922188998352483603126666045971818077 : Int) = (145155737478299620470138901030778006240812181770855 : Int) * 7 * 142279761370251560312714050354800446666577995974011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH4)) = N3.frac (145155737478299620470138901030778006240812181770855) (995958329591760922188998352483603126666045971818077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (995958329591760922188998352483603126666045971818077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (995958329591760922188998352483603126666045971818077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145155737478299620470138901030778006240812181770855 : Int) * 995958329591760922188998352483603126666045971818077 = (145155737478299620470138901030778006240812181770855 : Int) * 995958329591760922188998352483603126666045971818077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH4)) = q11EdgeS004G004082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 3 2 q11EdgeS004G004082P03LogH4 q11EdgeS004G004082P03LogH3 q11EdgeS004G004082P03LogH4_exact hBridge32
theorem q11EdgeS004G004082P03LogH2_exact : hsum (q11EdgeS004G004082P03LogY ^ 2) 2 4 = q11EdgeS004G004082P03LogH2 := by
  have hBridge1 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt2 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge6 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge8 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogH2 = N3.frac (3648376905221955270184501112635512133085115057935315434091307645555469235552) (17909620936670166309100922770783034669434222076860030167615544082807186135385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P03LogH3 = N3.frac (145155737478299620470138901030778006240812181770855) (995958329591760922188998352483603126666045971818077) := rfl
  have hInt19 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (995958329591760922188998352483603126666045971818077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3581924187334033261820184554156606933886844415372006033523108816561437227077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91560580439139038636809 : Int) * (145155737478299620470138901030778006240812181770855 : Int) * (3581924187334033261820184554156606933886844415372006033523108816561437227077 : Int) = (13290543577584401672863311695781039839654128512661880113639765798806401695 : Int) * 3596459892857413755317001 * 995958329591760922188998352483603126666045971818077 := rfl
  have hBridge23 : ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH3) = N3.frac (13290543577584401672863311695781039839654128512661880113639765798806401695) (3581924187334033261820184554156606933886844415372006033523108816561437227077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3581924187334033261820184554156606933886844415372006033523108816561437227077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17909620936670166309100922770783034669434222076860030167615544082807186135385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3581924187334033261820184554156606933886844415372006033523108816561437227077 + (13290543577584401672863311695781039839654128512661880113639765798806401695 : Int) * 5) * (17909620936670166309100922770783034669434222076860030167615544082807186135385 : Int) = (3648376905221955270184501112635512133085115057935315434091307645555469235552 : Int) * 5 * 3581924187334033261820184554156606933886844415372006033523108816561437227077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH3)) = N3.frac (3648376905221955270184501112635512133085115057935315434091307645555469235552) (17909620936670166309100922770783034669434222076860030167615544082807186135385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17909620936670166309100922770783034669434222076860030167615544082807186135385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17909620936670166309100922770783034669434222076860030167615544082807186135385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3648376905221955270184501112635512133085115057935315434091307645555469235552 : Int) * 17909620936670166309100922770783034669434222076860030167615544082807186135385 = (3648376905221955270184501112635512133085115057935315434091307645555469235552 : Int) * 17909620936670166309100922770783034669434222076860030167615544082807186135385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH3)) = q11EdgeS004G004082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 2 3 q11EdgeS004G004082P03LogH3 q11EdgeS004G004082P03LogH2 q11EdgeS004G004082P03LogH3_exact hBridge32
theorem q11EdgeS004G004082P03LogH1_exact : hsum (q11EdgeS004G004082P03LogY ^ 2) 1 5 = q11EdgeS004G004082P03LogH1 := by
  have hBridge1 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt2 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge6 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge8 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogH1 = N3.frac (21804458638774098815771220679154488127492269301575861876716885114397366440899712997536884164991360363) (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P03LogH2 = N3.frac (3648376905221955270184501112635512133085115057935315434091307645555469235552) (17909620936670166309100922770783034669434222076860030167615544082807186135385) := rfl
  have hInt19 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17909620936670166309100922770783034669434222076860030167615544082807186135385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91560580439139038636809 : Int) * (3648376905221955270184501112635512133085115057935315434091307645555469235552 : Int) * (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 : Int) = (334047507102871980016055491348892834265920735867924328247179621867632715278823006357433487398633568 : Int) * 3596459892857413755317001 * 17909620936670166309100922770783034669434222076860030167615544082807186135385 := rfl
  have hBridge23 : ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH2) = N3.frac (334047507102871980016055491348892834265920735867924328247179621867632715278823006357433487398633568) (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 + (334047507102871980016055491348892834265920735867924328247179621867632715278823006357433487398633568 : Int) * 3) * (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 : Int) = (21804458638774098815771220679154488127492269301575861876716885114397366440899712997536884164991360363 : Int) * 3 * 64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH2)) = N3.frac (21804458638774098815771220679154488127492269301575861876716885114397366440899712997536884164991360363) (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21804458638774098815771220679154488127492269301575861876716885114397366440899712997536884164991360363 : Int) * 64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 = (21804458638774098815771220679154488127492269301575861876716885114397366440899712997536884164991360363 : Int) * 64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH2)) = q11EdgeS004G004082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 1 4 q11EdgeS004G004082P03LogH2 q11EdgeS004G004082P03LogH1 q11EdgeS004G004082P03LogH2_exact hBridge32
theorem q11EdgeS004G004082P03LogH0_exact : hsum (q11EdgeS004G004082P03LogY ^ 2) 0 6 = q11EdgeS004G004082P03LogH0 := by
  have hBridge1 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt2 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge6 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge8 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082P03LogH0 = N3.frac (233648846443772128226677721734155144975724692014695792994911230295153678462739752398172351784884081050416967755056045630627052) (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082P03LogH1 = N3.frac (21804458638774098815771220679154488127492269301575861876716885114397366440899712997536884164991360363) (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385) := rfl
  have hInt19 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91560580439139038636809 : Int) * (21804458638774098815771220679154488127492269301575861876716885114397366440899712997536884164991360363 : Int) * (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 : Int) = (1996428889127355981176648867265187012458369961929547750943266887097139775144495785292472031616773665805495476343133995401667 : Int) * 3596459892857413755317001 * 64411233395013680507265495563416785879679045697123812645409116477589201176862669973538352032778180385 := rfl
  have hBridge23 : ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH1) = N3.frac (1996428889127355981176648867265187012458369961929547750943266887097139775144495785292472031616773665805495476343133995401667) (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 + (1996428889127355981176648867265187012458369961929547750943266887097139775144495785292472031616773665805495476343133995401667 : Int) * 1) * (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 : Int) = (233648846443772128226677721734155144975724692014695792994911230295153678462739752398172351784884081050416967755056045630627052 : Int) * 1 * 231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH1)) = N3.frac (233648846443772128226677721734155144975724692014695792994911230295153678462739752398172351784884081050416967755056045630627052) (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233648846443772128226677721734155144975724692014695792994911230295153678462739752398172351784884081050416967755056045630627052 : Int) * 231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 = (233648846443772128226677721734155144975724692014695792994911230295153678462739752398172351784884081050416967755056045630627052 : Int) * 231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082P03LogY ^ 2) * q11EdgeS004G004082P03LogH1)) = q11EdgeS004G004082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 0 5 q11EdgeS004G004082P03LogH1 q11EdgeS004G004082P03LogH0 q11EdgeS004G004082P03LogH1_exact hBridge32
theorem q11EdgeS004G004082P03LogP0_exact : (q11EdgeS004G004082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P03LogP0 := by
  have hBridge1 : q11EdgeS004G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082P03LogP1_exact : (q11EdgeS004G004082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P03LogP1 := by
  have hBridge1 : q11EdgeS004G004082P03LogP1 = N3.frac (91560580439139038636809) (3596459892857413755317001) := rfl
  have hBridge2 : q11EdgeS004G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt4 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge8 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge10 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (91560580439139038636809 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1 * 3596459892857413755317001 := rfl
  have hBridge15 : (q11EdgeS004G004082P03LogP0 * (q11EdgeS004G004082P03LogY ^ 2)) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91560580439139038636809 : Int) * 3596459892857413755317001 = (91560580439139038636809 : Int) * 3596459892857413755317001 := rfl
  have hBridge19 : (q11EdgeS004G004082P03LogP0 * (q11EdgeS004G004082P03LogY ^ 2)) = q11EdgeS004G004082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 0 q11EdgeS004G004082P03LogP0 q11EdgeS004G004082P03LogP1 q11EdgeS004G004082P03LogP0_exact hBridge19
theorem q11EdgeS004G004082P03LogP2_exact : (q11EdgeS004G004082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P03LogP2 := by
  have hBridge1 : q11EdgeS004G004082P03LogP2 = N3.frac (8383339890352050349300378033300827705009702481) (12934523760931960028428550032254586060597999634001) := rfl
  have hBridge2 : q11EdgeS004G004082P03LogP1 = N3.frac (91560580439139038636809) (3596459892857413755317001) := rfl
  have hBridge3 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt4 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge8 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge10 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge9.trans hBridge8
  have hInt11 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12934523760931960028428550032254586060597999634001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91560580439139038636809 : Int) * (91560580439139038636809 : Int) * (12934523760931960028428550032254586060597999634001 : Int) = (8383339890352050349300378033300827705009702481 : Int) * 3596459892857413755317001 * 3596459892857413755317001 := rfl
  have hBridge15 : (q11EdgeS004G004082P03LogP1 * (q11EdgeS004G004082P03LogY ^ 2)) = N3.frac (8383339890352050349300378033300827705009702481) (12934523760931960028428550032254586060597999634001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12934523760931960028428550032254586060597999634001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12934523760931960028428550032254586060597999634001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8383339890352050349300378033300827705009702481 : Int) * 12934523760931960028428550032254586060597999634001 = (8383339890352050349300378033300827705009702481 : Int) * 12934523760931960028428550032254586060597999634001 := rfl
  have hBridge19 : (q11EdgeS004G004082P03LogP1 * (q11EdgeS004G004082P03LogY ^ 2)) = q11EdgeS004G004082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 1 q11EdgeS004G004082P03LogP1 q11EdgeS004G004082P03LogP2 q11EdgeS004G004082P03LogP1_exact hBridge19
theorem q11EdgeS004G004082P03LogP3_exact : (q11EdgeS004G004082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P03LogP3 := by
  have hBridge1 : q11EdgeS004G004082P03LogP3 = N3.frac (767583466379221954185956370902813912618439142777774298172076905223129) (46518495939403029374288111092942947193335641758078000435365049565732951001) := rfl
  have hBridge2 : q11EdgeS004G004082P03LogP2 = N3.frac (8383339890352050349300378033300827705009702481) (12934523760931960028428550032254586060597999634001) := rfl
  have hBridge3 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt4 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge8 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge10 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge9.trans hBridge8
  have hInt11 : (12934523760931960028428550032254586060597999634001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46518495939403029374288111092942947193335641758078000435365049565732951001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8383339890352050349300378033300827705009702481 : Int) * (91560580439139038636809 : Int) * (46518495939403029374288111092942947193335641758078000435365049565732951001 : Int) = (767583466379221954185956370902813912618439142777774298172076905223129 : Int) * 12934523760931960028428550032254586060597999634001 * 3596459892857413755317001 := rfl
  have hBridge15 : (q11EdgeS004G004082P03LogP2 * (q11EdgeS004G004082P03LogY ^ 2)) = N3.frac (767583466379221954185956370902813912618439142777774298172076905223129) (46518495939403029374288111092942947193335641758078000435365049565732951001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46518495939403029374288111092942947193335641758078000435365049565732951001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46518495939403029374288111092942947193335641758078000435365049565732951001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (767583466379221954185956370902813912618439142777774298172076905223129 : Int) * 46518495939403029374288111092942947193335641758078000435365049565732951001 = (767583466379221954185956370902813912618439142777774298172076905223129 : Int) * 46518495939403029374288111092942947193335641758078000435365049565732951001 := rfl
  have hBridge19 : (q11EdgeS004G004082P03LogP2 * (q11EdgeS004G004082P03LogY ^ 2)) = q11EdgeS004G004082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 2 q11EdgeS004G004082P03LogP2 q11EdgeS004G004082P03LogP3 q11EdgeS004G004082P03LogP2_exact hBridge19
theorem q11EdgeS004G004082P03LogP4_exact : (q11EdgeS004G004082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P03LogP4 := by
  have hBridge1 : q11EdgeS004G004082P03LogP4 = N3.frac (70280387717167927573280524965743672722851190285963276951340366400417404321184166348137555361) (167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001) := rfl
  have hBridge2 : q11EdgeS004G004082P03LogP3 = N3.frac (767583466379221954185956370902813912618439142777774298172076905223129) (46518495939403029374288111092942947193335641758078000435365049565732951001) := rfl
  have hBridge3 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt4 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge8 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge10 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge9.trans hBridge8
  have hInt11 : (46518495939403029374288111092942947193335641758078000435365049565732951001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (767583466379221954185956370902813912618439142777774298172076905223129 : Int) * (91560580439139038636809 : Int) * (167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001 : Int) = (70280387717167927573280524965743672722851190285963276951340366400417404321184166348137555361 : Int) * 46518495939403029374288111092942947193335641758078000435365049565732951001 * 3596459892857413755317001 := rfl
  have hBridge15 : (q11EdgeS004G004082P03LogP3 * (q11EdgeS004G004082P03LogY ^ 2)) = N3.frac (70280387717167927573280524965743672722851190285963276951340366400417404321184166348137555361) (167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70280387717167927573280524965743672722851190285963276951340366400417404321184166348137555361 : Int) * 167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001 = (70280387717167927573280524965743672722851190285963276951340366400417404321184166348137555361 : Int) * 167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001 := rfl
  have hBridge19 : (q11EdgeS004G004082P03LogP3 * (q11EdgeS004G004082P03LogY ^ 2)) = q11EdgeS004G004082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 3 q11EdgeS004G004082P03LogP3 q11EdgeS004G004082P03LogP4 q11EdgeS004G004082P03LogP3_exact hBridge19
theorem q11EdgeS004G004082P03LogP5_exact : (q11EdgeS004G004082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P03LogP5 := by
  have hBridge1 : q11EdgeS004G004082P03LogP5 = N3.frac (6434913092871633303146880589334045833439291453283138298664357703587899525495057676797221147957336320892411209883049) (601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001) := rfl
  have hBridge2 : q11EdgeS004G004082P03LogP4 = N3.frac (70280387717167927573280524965743672722851190285963276951340366400417404321184166348137555361) (167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001) := rfl
  have hBridge3 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt4 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge8 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge10 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge9.trans hBridge8
  have hInt11 : (167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70280387717167927573280524965743672722851190285963276951340366400417404321184166348137555361 : Int) * (91560580439139038636809 : Int) * (601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001 : Int) = (6434913092871633303146880589334045833439291453283138298664357703587899525495057676797221147957336320892411209883049 : Int) * 167301904922113455863027261203679963323841677135386526351711990850881042017825116814385329955268001 * 3596459892857413755317001 := rfl
  have hBridge15 : (q11EdgeS004G004082P03LogP4 * (q11EdgeS004G004082P03LogY ^ 2)) = N3.frac (6434913092871633303146880589334045833439291453283138298664357703587899525495057676797221147957336320892411209883049) (601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6434913092871633303146880589334045833439291453283138298664357703587899525495057676797221147957336320892411209883049 : Int) * 601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001 = (6434913092871633303146880589334045833439291453283138298664357703587899525495057676797221147957336320892411209883049 : Int) * 601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001 := rfl
  have hBridge19 : (q11EdgeS004G004082P03LogP4 * (q11EdgeS004G004082P03LogY ^ 2)) = q11EdgeS004G004082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 4 q11EdgeS004G004082P03LogP4 q11EdgeS004G004082P03LogP5 q11EdgeS004G004082P03LogP4_exact hBridge19
theorem q11EdgeS004G004082P03LogP6_exact : (q11EdgeS004G004082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P03LogP6 := by
  have hBridge1 : q11EdgeS004G004082P03LogP6 = N3.frac (589184377858742160098508489941342497100972749409310120188942861838180905211682578951668921569468328886777226984109843988053720521276550641) (2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001) := rfl
  have hBridge2 : q11EdgeS004G004082P03LogP5 = N3.frac (6434913092871633303146880589334045833439291453283138298664357703587899525495057676797221147957336320892411209883049) (601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001) := rfl
  have hBridge3 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hInt4 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge8 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge10 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge9.trans hBridge8
  have hInt11 : (601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6434913092871633303146880589334045833439291453283138298664357703587899525495057676797221147957336320892411209883049 : Int) * (91560580439139038636809 : Int) * (2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001 : Int) = (589184377858742160098508489941342497100972749409310120188942861838180905211682578951668921569468328886777226984109843988053720521276550641 : Int) * 601694591051025382455846942511402488216276161176016221412903801059887113474273393799687999359135863336653174749903666585001 * 3596459892857413755317001 := rfl
  have hBridge15 : (q11EdgeS004G004082P03LogP5 * (q11EdgeS004G004082P03LogY ^ 2)) = N3.frac (589184377858742160098508489941342497100972749409310120188942861838180905211682578951668921569468328886777226984109843988053720521276550641) (2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (589184377858742160098508489941342497100972749409310120188942861838180905211682578951668921569468328886777226984109843988053720521276550641 : Int) * 2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001 = (589184377858742160098508489941342497100972749409310120188942861838180905211682578951668921569468328886777226984109843988053720521276550641 : Int) * 2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001 := rfl
  have hBridge19 : (q11EdgeS004G004082P03LogP5 * (q11EdgeS004G004082P03LogY ^ 2)) = q11EdgeS004G004082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03LogY ^ 2) 5 q11EdgeS004G004082P03LogP5 q11EdgeS004G004082P03LogP6 q11EdgeS004G004082P03LogP5_exact hBridge19
def q11EdgeS004G004082P03LogPositive : QI := ⟨((585176350195 : Rat) / 549755813888), ((1170352700589 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P03LogPositive_exact : logPos q11EdgeS004G004082P03LogArgument q11EdgeS004G004082P03LogK = q11EdgeS004G004082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082P03LogArgument q11EdgeS004G004082P03LogK q11EdgeS004G004082P03LogDown q11EdgeS004G004082P03LogUp q11EdgeS004G004082P03LogY q11EdgeS004G004082P03LogH0 q11EdgeS004G004082P03LogP6 q11EdgeS004G004082P03LogPositive
    q11EdgeS004G004082P03LogDown_exact q11EdgeS004G004082P03LogUp_exact q11EdgeS004G004082P03LogY_exact q11EdgeS004G004082P03LogH0_exact q11EdgeS004G004082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P03LogDown = N3.frac (796921838723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P03LogUp = N3.frac (199230459681) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082P03LogY = N3.frac (-302589789053) (1896433466499) := rfl
  have hBridge7 : q11EdgeS004G004082P03LogH0 = N3.frac (233648846443772128226677721734155144975724692014695792994911230295153678462739752398172351784884081050416967755056045630627052) (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385) := rfl
  have hBridge8 : q11EdgeS004G004082P03LogP6 = N3.frac (589184377858742160098508489941342497100972749409310120188942861838180905211682578951668921569468328886777226984109843988053720521276550641) (2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (796921838723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796921838722 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1896433466499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896433466498 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-302589789053 : Int) * 1 < (0 : Int) * 1896433466499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302589789052 rfl
  have hBridge16 : q11EdgeS004G004082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082P03LogY) = N3.frac (302589789053) (1896433466499) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-302589789053) (1896433466499))
  have hInt18 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-302589789053 : Int) * (233648846443772128226677721734155144975724692014695792994911230295153678462739752398172351784884081050416967755056045630627052 : Int) * (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 : Int) = (-70699755157897797505711278786552638663379167362530193578296744277471254494257410998600422789324982119103424930694311821563782020795261756 : Int) * 1896433466499 * 231652417554644772245501072866889957963266322052766245243967963408056538687595256612879879753267307384611472278712911635225385 := rfl
  have hBridge22 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0) = N3.frac (-70699755157897797505711278786552638663379167362530193578296744277471254494257410998600422789324982119103424930694311821563782020795261756) (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-70699755157897797505711278786552638663379167362530193578296744277471254494257410998600422789324982119103424930694311821563782020795261756 : Int) * (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 : Int) = (-141399510315795595011422557573105277326758334725060387156593488554942508988514821997200845578649964238206849861388623643127564041590523512 : Int) * 1 * 439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) = N3.frac (-141399510315795595011422557573105277326758334725060387156593488554942508988514821997200845578649964238206849861388623643127564041590523512) (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4103826009325400351939414179523823379619618890636354850732086405835883209636977724773238254703831193126114724295219618124334900540023502970336737504072349564499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302589789053 : Int) * (589184377858742160098508489941342497100972749409310120188942861838180905211682578951668921569468328886777226984109843988053720521276550641 : Int) * (4103826009325400351939414179523823379619618890636354850732086405835883209636977724773238254703831193126114724295219618124334900540023502970336737504072349564499 : Int) = (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973 : Int) * 1896433466499 * 2163970464464256132343400846462633747486696509626187588290861135477738665382519742323172493141696181735915606125987723245265186983699946299866902001 := rfl
  have hBridge32 : ((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) = N3.frac (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973) (4103826009325400351939414179523823379619618890636354850732086405835883209636977724773238254703831193126114724295219618124334900540023502970336737504072349564499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1896433466499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-302589789053 : Int) * (-302589789053 : Int) * (3596459892857413755317001 : Int) = (91560580439139038636809 : Int) * 1896433466499 * 1896433466499 := rfl
  have hBridge37 : (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) = N3.frac (91560580439139038636809) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082P03LogY ^ 2) = (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogY) := pow_two q11EdgeS004G004082P03LogY
  have hBridge39 : (q11EdgeS004G004082P03LogY ^ 2) = N3.frac (91560580439139038636809) (3596459892857413755317001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3596459892857413755317001 - (91560580439139038636809 : Int) * 1) * (3596459892857413755317001 : Int) = (3504899312418274716680192 : Int) * 1 * 3596459892857413755317001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2)) = N3.frac (3504899312418274716680192) (3596459892857413755317001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4103826009325400351939414179523823379619618890636354850732086405835883209636977724773238254703831193126114724295219618124334900540023502970336737504072349564499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3596459892857413755317001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3999348633620110842103132073904092062196925304947390122953771334786323475715726654109110436536503612516222350604918875635657615681664986318917360886915224567808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3504899312418274716680192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973 : Int) * 3596459892857413755317001 * (3999348633620110842103132073904092062196925304947390122953771334786323475715726654109110436536503612516222350604918875635657615681664986318917360886915224567808 : Int) = (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973 : Int) * 4103826009325400351939414179523823379619618890636354850732086405835883209636977724773238254703831193126114724295219618124334900540023502970336737504072349564499 * (3504899312418274716680192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))) = N3.frac (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973) (3999348633620110842103132073904092062196925304947390122953771334786323475715726654109110436536503612516222350604918875635657615681664986318917360886915224567808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3999348633620110842103132073904092062196925304947390122953771334786323475715726654109110436536503612516222350604918875635657615681664986318917360886915224567808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973 : Int) * (1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904 : Int) = (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973 : Int) * 1 * 3999348633620110842103132073904092062196925304947390122953771334786323475715726654109110436536503612516222350604918875635657615681664986318917360886915224567808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2)))) = N3.frac (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973) (1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G004082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G004082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G004082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((199230459681 : Int) * 1099511627776 - (796921838723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G004082P03LogUp - q11EdgeS004G004082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (796921838723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (796921838723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (796921838723 : Int) = (1 : Int) * 1099511627776 * (796921838723 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082P03LogUp - q11EdgeS004G004082P03LogDown) / q11EdgeS004G004082P03LogDown) = N3.frac (1) (796921838723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (769874611971871337104852924226537721972908121202372598668600981946367269075277380916003759033276945409372802491446883559864091018720509866391591970731180729303040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-141399510315795595011422557573105277326758334725060387156593488554942508988514821997200845578649964238206849861388623643127564041590523512 : Int) * 1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904 - (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973 : Int) * 439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115) * (769874611971871337104852924226537721972908121202372598668600981946367269075277380916003759033276945409372802491446883559864091018720509866391591970731180729303040 : Int) = (-247795523309694614896807357470324466799952092418865212468071928671548833254166275327990238202836554906403297581361266422921593513242619053288950230268561824531757 : Int) * 439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 * 1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) = N3.frac (-247795523309694614896807357470324466799952092418865212468071928671548833254166275327990238202836554906403297581361266422921593513242619053288950230268561824531757) (769874611971871337104852924226537721972908121202372598668600981946367269075277380916003759033276945409372802491446883559864091018720509866391591970731180729303040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (769874611971871337104852924226537721972908121202372598668600981946367269075277380916003759033276945409372802491446883559864091018720509866391591970731180729303040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (73420964429080136976704876349118969151774227257001170985088442034374930293586481181717277434661573925912170647759140354143532850143481241835745999405973504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-247795523309694614896807357470324466799952092418865212468071928671548833254166275327990238202836554906403297581361266422921593513242619053288950230268561824531757 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 769874611971871337104852924226537721972908121202372598668600981946367269075277380916003759033276945409372802491446883559864091018720509866391591970731180729303040) * (73420964429080136976704876349118969151774227257001170985088442034374930293586481181717277434661573925912170647759140354143532850143481241835745999405973504000000000000000000000 : Int) = (78151446345927663231189117119389811206336054713026528827734226929014798403780982593001592991640140372341618122418712591328623357241937252684009603818763893825369041943843546211 : Int) * 769874611971871337104852924226537721972908121202372598668600981946367269075277380916003759033276945409372802491446883559864091018720509866391591970731180729303040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) + ((q11EdgeS004G004082P03LogK : Rat) * L2.lo)) = N3.frac (78151446345927663231189117119389811206336054713026528827734226929014798403780982593001592991640140372341618122418712591328623357241937252684009603818763893825369041943843546211) (73420964429080136976704876349118969151774227257001170985088442034374930293586481181717277434661573925912170647759140354143532850143481241835745999405973504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-141399510315795595011422557573105277326758334725060387156593488554942508988514821997200845578649964238206849861388623643127564041590523512 : Int) * 1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904 + (178281176609599834056125237671280398541407608284864579622230297066685283929255619876180516860001423323214347434126097075325915544564888656735661932973 : Int) * 439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115) * (256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680 : Int) = (-82598507724139369635805161749036011264355395180660451362908734120810501504272868900821136966059185641400733874162072966214832921747221361324661988194034045380849 : Int) * 439313397246028786188083943874179714981449540835269620060154536815641847727899576508633243651979004564766515821803569698419947472711877115 * 1999674316810055421051566036952046031098462652473695061476885667393161737857863327054555218268251806258111175302459437817828807840832493159458680443457612283904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) = N3.frac (-82598507724139369635805161749036011264355395180660451362908734120810501504272868900821136966059185641400733874162072966214832921747221361324661988194034045380849) (256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (796921838723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-82598507724139369635805161749036011264355395180660451362908734120810501504272868900821136966059185641400733874162072966214832921747221361324661988194034045380849 : Int) * 796921838723 + (1 : Int) * 256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680) * (256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680 : Int) = (-82598507723817349510131971331533735502206309072556442484050204065727713785731350442412118839061540048970884371393551255395758720899729904084028752628859290216689 : Int) * 256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680 * 796921838723 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) + ((q11EdgeS004G004082P03LogUp - q11EdgeS004G004082P03LogDown) / q11EdgeS004G004082P03LogDown)) = N3.frac (-82598507723817349510131971331533735502206309072556442484050204065727713785731350442412118839061540048970884371393551255395758720899729904084028752628859290216689) (256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24473654809693378992234958783039656383924742419000390328362814011458310097862160393905759144887191308637390215919713451381177616714493747278581999801991168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-82598507723817349510131971331533735502206309072556442484050204065727713785731350442412118839061540048970884371393551255395758720899729904084028752628859290216689 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680) * (24473654809693378992234958783039656383924742419000390328362814011458310097862160393905759144887191308637390215919713451381177616714493747278581999801991168000000000000000000000 : Int) = (26050482119703833909703089060003913552681389494492658468264566424050542500964479509958871204116281122589349671318702897682288125672643632089629894821105532993722752545501049823 : Int) * 256624870657290445701617641408845907324302707067457532889533660648789089691759126972001253011092315136457600830482294519954697006240169955463863990243726909767680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) + ((q11EdgeS004G004082P03LogUp - q11EdgeS004G004082P03LogDown) / q11EdgeS004G004082P03LogDown)) + ((q11EdgeS004G004082P03LogK : Rat) * L2.hi)) = N3.frac (26050482119703833909703089060003913552681389494492658468264566424050542500964479509958871204116281122589349671318702897682288125672643632089629894821105532993722752545501049823) (24473654809693378992234958783039656383924742419000390328362814011458310097862160393905759144887191308637390215919713451381177616714493747278581999801991168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (73420964429080136976704876349118969151774227257001170985088442034374930293586481181717277434661573925912170647759140354143532850143481241835745999405973504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1170352700390 : Int) * 73420964429080136976704876349118969151774227257001170985088442034374930293586481181717277434661573925912170647759140354143532850143481241835745999405973504000000000000000000000 ≤ (78151446345927663231189117119389811206336054713026528827734226929014798403780982593001592991640140372341618122418712591328623357241937252684009603818763893825369041943843546211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47579233675047416764169507195807092560732267062674386721349722116760934803168872824299470855544558958974103757137133242199916212472853226265528288957084231593036676328887156736 rfl
  have hInt115 : (78151446345927663231189117119389811206336054713026528827734226929014798403780982593001592991640140372341618122418712591328623357241937252684009603818763893825369041943843546211 : Int) * 1099511627776 < ((1170352700390 : Int)+1) * 73420964429080136976704876349118969151774227257001170985088442034374930293586481181717277434661573925912170647759140354143532850143481241835745999405973504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25841730754032720212535369153311876591041960194326784263738719917613995490417608357417806579117014966938066890622007111943616637670628015570217710448889272406963323671112843263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) + ((q11EdgeS004G004082P03LogK : Rat) * L2.lo))) = N3.frac (1170352700390) 1099511627776 := root129_rdn_cert (1170352700390 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24473654809693378992234958783039656383924742419000390328362814011458310097862160393905759144887191308637390215919713451381177616714493747278581999801991168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1170352700589 : Int)-1) * 24473654809693378992234958783039656383924742419000390328362814011458310097862160393905759144887191308637390215919713451381177616714493747278581999801991168000000000000000000000 < (26050482119703833909703089060003913552681389494492658468264566424050542500964479509958871204116281122589349671318702897682288125672643632089629894821105532993722752545501049823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2004001300419759667068906813224851961702035497668795745288661323594933567858208064423488007865011478872535492509132429059129943301414944679372173283771257351106796403606683647 rfl
  have hInt119 : (26050482119703833909703089060003913552681389494492658468264566424050542500964479509958871204116281122589349671318702897682288125672643632089629894821105532993722752545501049823 : Int) * 1099511627776 ≤ (1170352700589 : Int) * 24473654809693378992234958783039656383924742419000390328362814011458310097862160393905759144887191308637390215919713451381177616714493747278581999801991168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22469653509273619325166051969814804422222706921331594583074152687863376530003952329482271137022179829764854723410581022322047673413078802599209826518219910648893203596393316352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) + ((q11EdgeS004G004082P03LogUp - q11EdgeS004G004082P03LogDown) / q11EdgeS004G004082P03LogDown)) + ((q11EdgeS004G004082P03LogK : Rat) * L2.hi))) = N3.frac (1170352700589) 1099511627776 := root129_rup_cert (1170352700589 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082P03LogPositive.lo = N3.frac (585176350195) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G004082P03LogPositive.hi = N3.frac (1170352700589) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1170352700390 : Int) * 549755813888 = (585176350195 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) + ((q11EdgeS004G004082P03LogK : Rat) * L2.lo))) = q11EdgeS004G004082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1170352700589 : Int) * 1099511627776 = (1170352700589 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082P03LogY * q11EdgeS004G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082P03LogY) * q11EdgeS004G004082P03LogP6) / ((1 : Rat) - (q11EdgeS004G004082P03LogY ^ 2))))) + ((q11EdgeS004G004082P03LogUp - q11EdgeS004G004082P03LogDown) / q11EdgeS004G004082P03LogDown)) + ((q11EdgeS004G004082P03LogK : Rat) * L2.hi))) = q11EdgeS004G004082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082P03LogValue : QI := ⟨((585176350195 : Rat) / 549755813888), ((1170352700589 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G004082P03LogValue_exact : logI q11EdgeS004G004082P03LogArgument = q11EdgeS004G004082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082P03LogArgument q11EdgeS004G004082P03LogK q11EdgeS004G004082P03LogPositive q11EdgeS004G004082P03LogValue q11EdgeS004G004082P03LogK_exact q11EdgeS004G004082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P03LogArgument = N3.frac (20579513807573386994123565075099633386961) (7098379547997683918697174323700001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7098379547997683918697174323700001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7098379547997683918697174323700001562499 rfl
  have hInt7 : (0 : Int) * 7098379547997683918697174323700001562500 < (20579513807573386994123565075099633386961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20579513807573386994123565075099633386960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P03LogPositive.lo = N3.frac (585176350195) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G004082P03LogPositive.hi = N3.frac (1170352700589) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G004082P03LogValue.lo = N3.frac (585176350195) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G004082P03LogValue.hi = N3.frac (1170352700589) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585176350195 : Int) * 549755813888 = (585176350195 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G004082P03LogPositive.lo = q11EdgeS004G004082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1170352700589 : Int) * 1099511627776 = (1170352700589 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G004082P03LogPositive.hi = q11EdgeS004G004082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082P03AtanMagnitude : Rat := ((44807438802446367677 : Rat) / 16700481228125000000)
def q11EdgeS004G004082P03AtanReduced : Rat := ((16700481228125000000 : Rat) / 44807438802446367677)
def q11EdgeS004G004082P03AtanRatio : Rat := ((21994486110053632323 : Rat) / 195930236437910470708)
def q11EdgeS004G004082P03AtanDown : Rat := ((123427571285 : Rat) / 1099511627776)
def q11EdgeS004G004082P03AtanUp : Rat := ((61713785643 : Rat) / 549755813888)
def q11EdgeS004G004082P03AtanIndex : Nat := 1
theorem q11EdgeS004G004082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082P03AtanArgument = q11EdgeS004G004082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082P03AtanArgument = N3.frac (44807438802446367677) (16700481228125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16700481228125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16700481228124999999 rfl
  have hInt5 : (0 : Int) * 16700481228125000000 ≤ (44807438802446367677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44807438802446367677 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082P03AtanMagnitude = N3.frac (44807438802446367677) (16700481228125000000) := rfl
  have hInt8 : (16700481228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16700481228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (44807438802446367677 : Int) * 16700481228125000000 = (44807438802446367677 : Int) * 16700481228125000000 := rfl
  have hBridge11 : q11EdgeS004G004082P03AtanArgument = q11EdgeS004G004082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082P03AtanMagnitude = q11EdgeS004G004082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G004082P03AtanMagnitude = N3.frac (44807438802446367677) (16700481228125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16700481228125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16700481228124999999 rfl
  have hInt5 : (1 : Int) * 16700481228125000000 < (44807438802446367677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28106957574321367676 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (16700481228125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 16700481228125000000 * (44807438802446367677 : Int) = (16700481228125000000 : Int) * 1 * (44807438802446367677 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082P03AtanMagnitude) = N3.frac (16700481228125000000) (44807438802446367677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082P03AtanReduced = N3.frac (16700481228125000000) (44807438802446367677) := rfl
  have hInt14 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16700481228125000000 : Int) * 44807438802446367677 = (16700481228125000000 : Int) * 44807438802446367677 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082P03AtanMagnitude) = q11EdgeS004G004082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082P03AtanIndex_exact : atIdx q11EdgeS004G004082P03AtanReduced = q11EdgeS004G004082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G004082P03AtanReduced = N3.frac (16700481228125000000) (44807438802446367677) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (44807438802446367677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44807438802446367676 rfl
  have hInt12 : (1 : Int) * 44807438802446367677 ≤ (16700481228125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88796411022553632323 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G004082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (44807438802446367677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44807438802446367676 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (16700481228125000000 : Int) * 8 < (3 : Int) * 44807438802446367677 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818466582339103030 rfl
  have hBridge25 : q11EdgeS004G004082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G004082P03AtanIndex]
theorem q11EdgeS004G004082P03AtanRatio_exact : (q11EdgeS004G004082P03AtanReduced - (q11EdgeS004G004082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082P03AtanReduced * ((q11EdgeS004G004082P03AtanIndex : Rat) / 4)) = q11EdgeS004G004082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G004082P03AtanReduced = N3.frac (16700481228125000000) (44807438802446367677) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G004082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G004082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G004082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179229755209785470708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((16700481228125000000 : Int) * 4 - (1 : Int) * 44807438802446367677) * (179229755209785470708 : Int) = (21994486110053632323 : Int) * 44807438802446367677 * 4 := rfl
  have hBridge16 : (q11EdgeS004G004082P03AtanReduced - ((q11EdgeS004G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (21994486110053632323) (179229755209785470708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16700481228125000000 : Int) * (1 : Int) * (44807438802446367677 : Int) = (4175120307031250000 : Int) * 44807438802446367677 * 4 := rfl
  have hBridge22 : (q11EdgeS004G004082P03AtanReduced * ((q11EdgeS004G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4175120307031250000) (44807438802446367677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 44807438802446367677 + (4175120307031250000 : Int) * 1) * (44807438802446367677 : Int) = (48982559109477617677 : Int) * 1 * 44807438802446367677 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082P03AtanReduced * ((q11EdgeS004G004082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (48982559109477617677) (44807438802446367677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (179229755209785470708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (44807438802446367677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195930236437910470708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48982559109477617677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21994486110053632323 : Int) * 44807438802446367677 * (195930236437910470708 : Int) = (21994486110053632323 : Int) * 179229755209785470708 * (48982559109477617677 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P03AtanReduced - ((q11EdgeS004G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P03AtanReduced * ((q11EdgeS004G004082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21994486110053632323) (195930236437910470708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082P03AtanRatio = N3.frac (21994486110053632323) (195930236437910470708) := rfl
  have hInt35 : (195930236437910470708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (195930236437910470708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21994486110053632323 : Int) * 195930236437910470708 = (21994486110053632323 : Int) * 195930236437910470708 := rfl
  have hBridge38 : ((q11EdgeS004G004082P03AtanReduced - ((q11EdgeS004G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082P03AtanReduced * ((q11EdgeS004G004082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082P03AtanDown_exact : rdn q11EdgeS004G004082P03AtanRatio = q11EdgeS004G004082P03AtanDown := by
  have hBridge1 : q11EdgeS004G004082P03AtanRatio = N3.frac (21994486110053632323) (195930236437910470708) := rfl
  have hInt2 : 0 < (195930236437910470708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123427571285 : Int) * 195930236437910470708 ≤ (21994486110053632323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134592454363563783868 rfl
  have hInt4 : (21994486110053632323 : Int) * 1099511627776 < ((123427571285 : Int)+1) * 195930236437910470708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61337782074346686839 rfl
  have hBridge5 : (rdn q11EdgeS004G004082P03AtanRatio) = N3.frac (123427571285) 1099511627776 := root129_rdn_cert (123427571285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123427571285 : Int) * 1099511627776 = (123427571285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082P03AtanRatio) = q11EdgeS004G004082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082P03AtanUp_exact : rup q11EdgeS004G004082P03AtanRatio = q11EdgeS004G004082P03AtanUp := by
  have hBridge1 : q11EdgeS004G004082P03AtanRatio = N3.frac (21994486110053632323) (195930236437910470708) := rfl
  have hInt2 : 0 < (195930236437910470708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123427571286 : Int)-1) * 195930236437910470708 < (21994486110053632323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134592454363563783867 rfl
  have hInt4 : (21994486110053632323 : Int) * 1099511627776 ≤ (123427571286 : Int) * 195930236437910470708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61337782074346686840 rfl
  have hBridge5 : (rup q11EdgeS004G004082P03AtanRatio) = N3.frac (123427571286) 1099511627776 := root129_rup_cert (123427571286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082P03AtanUp = N3.frac (61713785643) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123427571286 : Int) * 549755813888 = (61713785643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082P03AtanRatio) = q11EdgeS004G004082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082P03AtanH0 : Rat := ((1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G004082P03AtanH1 : Rat := ((489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G004082P03AtanH2 : Rat := ((1213510723677077238681844791730578354003057009102264837349146673041118610893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G004082P03AtanH3 : Rat := ((143285157749863745632774698416374224156714383142799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G004082P03AtanH4 : Rat := ((13161074727581097112806911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082P03AtanP1 : Rat := ((15234365353313756551225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082P03AtanP2 : Rat := ((232085887718246578475616262588286606049000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082P03AtanP3 : Rat := ((3535681206847922368758193577065009251133080139371140284457869515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082P03AtanP4 : Rat := ((53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082P03AtanP5 : Rat := ((820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082P03AtanP6 : Rat := ((12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082P03AtanH6_exact : hsum (-q11EdgeS004G004082P03AtanDown ^ 2) 6 0 = q11EdgeS004G004082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge8 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (-15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082P03AtanH5_exact : hsum (-q11EdgeS004G004082P03AtanDown ^ 2) 5 1 = q11EdgeS004G004082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge8 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (-15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15234365353313756551225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH6)) = q11EdgeS004G004082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P03AtanDown ^ 2) 5 0 q11EdgeS004G004082P03AtanH6 q11EdgeS004G004082P03AtanH5 q11EdgeS004G004082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4afe471bec9d2c32 : q11EdgeS004G004082P03AtanH4 = N3.frac (13161074727581097112806911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanH4_exact : hsum (-q11EdgeS004G004082P03AtanDown ^ 2) 4 2 = q11EdgeS004G004082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge8 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (-15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P03AtanH4 = N3.frac (13161074727581097112806911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4afe471bec9d2c32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15234365353313756551225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15234365353313756551225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH5) = N3.frac (-15234365353313756551225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15234365353313756551225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13161074727581097112806911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH5)) = N3.frac (13161074727581097112806911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13161074727581097112806911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13161074727581097112806911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH5)) = q11EdgeS004G004082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P03AtanDown ^ 2) 4 1 q11EdgeS004G004082P03AtanH5 q11EdgeS004G004082P03AtanH4 q11EdgeS004G004082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07c5de99d6ffb8df : q11EdgeS004G004082P03AtanH3 = N3.frac (143285157749863745632774698416374224156714383142799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanH3_exact : hsum (-q11EdgeS004G004082P03AtanDown ^ 2) 3 3 = q11EdgeS004G004082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge8 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (-15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P03AtanH3 = N3.frac (143285157749863745632774698416374224156714383142799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07c5de99d6ffb8df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P03AtanH4 = N3.frac (13161074727581097112806911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4afe471bec9d2c32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15234365353313756551225 : Int) * (13161074727581097112806911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-200500620842234752770014288933970684174705515975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH4) = N3.frac (-200500620842234752770014288933970684174705515975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-200500620842234752770014288933970684174705515975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143285157749863745632774698416374224156714383142799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH4)) = N3.frac (143285157749863745632774698416374224156714383142799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143285157749863745632774698416374224156714383142799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143285157749863745632774698416374224156714383142799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH4)) = q11EdgeS004G004082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P03AtanDown ^ 2) 3 2 q11EdgeS004G004082P03AtanH4 q11EdgeS004G004082P03AtanH3 q11EdgeS004G004082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d72e2a9d42e6ad6 : q11EdgeS004G004082P03AtanH2 = N3.frac (1213510723677077238681844791730578354003057009102264837349146673041118610893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanH2_exact : hsum (-q11EdgeS004G004082P03AtanDown ^ 2) 2 4 = q11EdgeS004G004082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge8 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (-15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P03AtanH2 = N3.frac (1213510723677077238681844791730578354003057009102264837349146673041118610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d72e2a9d42e6ad6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P03AtanH3 = N3.frac (143285157749863745632774698416374224156714383142799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07c5de99d6ffb8df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15234365353313756551225 : Int) * (143285157749863745632774698416374224156714383142799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2182858442868620343876075256852835493077866286507820125825284890933378775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH3) = N3.frac (-2182858442868620343876075256852835493077866286507820125825284890933378775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2182858442868620343876075256852835493077866286507820125825284890933378775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213510723677077238681844791730578354003057009102264837349146673041118610893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH3)) = N3.frac (1213510723677077238681844791730578354003057009102264837349146673041118610893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213510723677077238681844791730578354003057009102264837349146673041118610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213510723677077238681844791730578354003057009102264837349146673041118610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH3)) = q11EdgeS004G004082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P03AtanDown ^ 2) 2 3 q11EdgeS004G004082P03AtanH3 q11EdgeS004G004082P03AtanH2 q11EdgeS004G004082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_78c71a7d93bcc8d2 : q11EdgeS004G004082P03AtanH1 = N3.frac (489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanH1_exact : hsum (-q11EdgeS004G004082P03AtanDown ^ 2) 1 5 = q11EdgeS004G004082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge8 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (-15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P03AtanH1 = N3.frac (489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78c71a7d93bcc8d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P03AtanH2 = N3.frac (1213510723677077238681844791730578354003057009102264837349146673041118610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d72e2a9d42e6ad6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15234365353313756551225 : Int) * (1213510723677077238681844791730578354003057009102264837349146673041118610893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3697413144932153836963016278052117114750011043855597082445002097719218068296374329639790079498785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH2) = N3.frac (-3697413144932153836963016278052117114750011043855597082445002097719218068296374329639790079498785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3697413144932153836963016278052117114750011043855597082445002097719218068296374329639790079498785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH2)) = N3.frac (489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH2)) = q11EdgeS004G004082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P03AtanDown ^ 2) 1 4 q11EdgeS004G004082P03AtanH2 q11EdgeS004G004082P03AtanH1 q11EdgeS004G004082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9df4936ba34121ce : q11EdgeS004G004082P03AtanH0 = N3.frac (1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanH0_exact : hsum (-q11EdgeS004G004082P03AtanDown ^ 2) 0 6 = q11EdgeS004G004082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge8 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (-15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082P03AtanH0 = N3.frac (1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9df4936ba34121ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082P03AtanH1 = N3.frac (489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78c71a7d93bcc8d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15234365353313756551225 : Int) * (489715592152798075196286997847114421358474733620531192775321609309213538587031592725664452002850271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7460506250070117154050373911553870755140010295457921164519201863190205540355878365820414853539676901776054507899016631975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH1) = N3.frac (-7460506250070117154050373911553870755140010295457921164519201863190205540355878365820414853539676901776054507899016631975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7460506250070117154050373911553870755140010295457921164519201863190205540355878365820414853539676901776054507899016631975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH1)) = N3.frac (1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082P03AtanDown ^ 2)) * q11EdgeS004G004082P03AtanH1)) = q11EdgeS004G004082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082P03AtanDown ^ 2) 0 5 q11EdgeS004G004082P03AtanH1 q11EdgeS004G004082P03AtanH0 q11EdgeS004G004082P03AtanH1_exact hBridge33
theorem q11EdgeS004G004082P03AtanP0_exact : (q11EdgeS004G004082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc7f799f9f7915cd : q11EdgeS004G004082P03AtanP1 = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanP1_exact : (q11EdgeS004G004082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G004082P03AtanP1 = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc7f799f9f7915cd
  have hBridge2 : q11EdgeS004G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge10 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15234365353313756551225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P03AtanP0 * (q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15234365353313756551225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15234365353313756551225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P03AtanP0 * (q11EdgeS004G004082P03AtanDown ^ 2)) = q11EdgeS004G004082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03AtanDown ^ 2) 0 q11EdgeS004G004082P03AtanP0 q11EdgeS004G004082P03AtanP1 q11EdgeS004G004082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfc116e776aef7d2 : q11EdgeS004G004082P03AtanP2 = N3.frac (232085887718246578475616262588286606049000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanP2_exact : (q11EdgeS004G004082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G004082P03AtanP2 = N3.frac (232085887718246578475616262588286606049000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfc116e776aef7d2
  have hBridge2 : q11EdgeS004G004082P03AtanP1 = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc7f799f9f7915cd
  have hBridge3 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge10 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15234365353313756551225 : Int) * (15234365353313756551225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (232085887718246578475616262588286606049000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P03AtanP1 * (q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (232085887718246578475616262588286606049000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232085887718246578475616262588286606049000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (232085887718246578475616262588286606049000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P03AtanP1 * (q11EdgeS004G004082P03AtanDown ^ 2)) = q11EdgeS004G004082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03AtanDown ^ 2) 1 q11EdgeS004G004082P03AtanP1 q11EdgeS004G004082P03AtanP2 q11EdgeS004G004082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f44348570c3eb18b : q11EdgeS004G004082P03AtanP3 = N3.frac (3535681206847922368758193577065009251133080139371140284457869515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanP3_exact : (q11EdgeS004G004082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G004082P03AtanP3 = N3.frac (3535681206847922368758193577065009251133080139371140284457869515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f44348570c3eb18b
  have hBridge2 : q11EdgeS004G004082P03AtanP2 = N3.frac (232085887718246578475616262588286606049000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfc116e776aef7d2
  have hBridge3 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge10 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232085887718246578475616262588286606049000625 : Int) * (15234365353313756551225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3535681206847922368758193577065009251133080139371140284457869515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P03AtanP2 * (q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (3535681206847922368758193577065009251133080139371140284457869515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3535681206847922368758193577065009251133080139371140284457869515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3535681206847922368758193577065009251133080139371140284457869515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P03AtanP2 * (q11EdgeS004G004082P03AtanDown ^ 2)) = q11EdgeS004G004082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03AtanDown ^ 2) 2 q11EdgeS004G004082P03AtanP2 q11EdgeS004G004082P03AtanP3 q11EdgeS004G004082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_778830ba89ef3aa0 : q11EdgeS004G004082P03AtanP4 = N3.frac (53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanP4_exact : (q11EdgeS004G004082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G004082P03AtanP4 = N3.frac (53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_778830ba89ef3aa0
  have hBridge2 : q11EdgeS004G004082P03AtanP3 = N3.frac (3535681206847922368758193577065009251133080139371140284457869515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f44348570c3eb18b
  have hBridge3 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge10 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3535681206847922368758193577065009251133080139371140284457869515625 : Int) * (15234365353313756551225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P03AtanP3 * (q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P03AtanP3 * (q11EdgeS004G004082P03AtanDown ^ 2)) = q11EdgeS004G004082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03AtanDown ^ 2) 3 q11EdgeS004G004082P03AtanP3 q11EdgeS004G004082P03AtanP4 q11EdgeS004G004082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_136df8548601dd5b : q11EdgeS004G004082P03AtanP5 = N3.frac (820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanP5_exact : (q11EdgeS004G004082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G004082P03AtanP5 = N3.frac (820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_136df8548601dd5b
  have hBridge2 : q11EdgeS004G004082P03AtanP4 = N3.frac (53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_778830ba89ef3aa0
  have hBridge3 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge10 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53863859277966558016335163840784415866787135627666345905688163052979558748658561250390625 : Int) * (15234365353313756551225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P03AtanP4 * (q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P03AtanP4 * (q11EdgeS004G004082P03AtanDown ^ 2)) = q11EdgeS004G004082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03AtanDown ^ 2) 4 q11EdgeS004G004082P03AtanP4 q11EdgeS004G004082P03AtanP5 q11EdgeS004G004082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_db23391e4d18c5f1 : q11EdgeS004G004082P03AtanP6 = N3.frac (12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanP6_exact : (q11EdgeS004G004082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G004082P03AtanP6 = N3.frac (12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_db23391e4d18c5f1
  have hBridge2 : q11EdgeS004G004082P03AtanP5 = N3.frac (820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_136df8548601dd5b
  have hBridge3 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123427571285 : Int) * (123427571285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15234365353313756551225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082P03AtanDown ^ 2) = (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanDown) := pow_two q11EdgeS004G004082P03AtanDown
  have hBridge10 : (q11EdgeS004G004082P03AtanDown ^ 2) = N3.frac (15234365353313756551225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (820581711580021466459444333925713711643705245753321389005462075222893110367600354053180681989008611184072265625 : Int) * (15234365353313756551225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082P03AtanP5 * (q11EdgeS004G004082P03AtanDown ^ 2)) = N3.frac (12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082P03AtanP5 * (q11EdgeS004G004082P03AtanDown ^ 2)) = q11EdgeS004G004082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082P03AtanDown ^ 2) 5 q11EdgeS004G004082P03AtanP5 q11EdgeS004G004082P03AtanP6 q11EdgeS004G004082P03AtanP5_exact hBridge19
def q11EdgeS004G004082P03AtanSeries : QI := ⟨((3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815 : Rat) / (9009 * 2 ^ 520)), ((3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G004082P03AtanShifted : QI := ⟨((5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G004082P03AtanPositive : QI := ⟨((17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G004082P03AtanValue : QI := ⟨((667419470791 : Rat) / 549755813888), ((83427433849 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_40b8fc13fd0948e2 : q11EdgeS004G004082P03AtanSeries.lo = N3.frac (3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74cb92d698e10ad1 : q11EdgeS004G004082P03AtanSeries.hi = N3.frac (3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanSeries_exact : atser q11EdgeS004G004082P03AtanRatio = q11EdgeS004G004082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082P03AtanRatio q11EdgeS004G004082P03AtanDown q11EdgeS004G004082P03AtanUp q11EdgeS004G004082P03AtanH0 q11EdgeS004G004082P03AtanP6 q11EdgeS004G004082P03AtanSeries
    q11EdgeS004G004082P03AtanDown_exact q11EdgeS004G004082P03AtanUp_exact q11EdgeS004G004082P03AtanH0_exact q11EdgeS004G004082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P03AtanDown = N3.frac (123427571285) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082P03AtanUp = N3.frac (61713785643) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G004082P03AtanH0 = N3.frac (1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9df4936ba34121ce
  have hBridge7 : q11EdgeS004G004082P03AtanP6 = N3.frac (12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_db23391e4d18c5f1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (123427571285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123427571285 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (123427571285 : Int) * (1782038659264157535477501612286533358155346104135193973227127732219478596517315069512523814969595840283304843669214996277593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (219952703648952629855619246764198527909249417371993687407793689664320085737172658479061763372419940684207083187367814913043619655717005 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanH0) = N3.frac (219952703648952629855619246764198527909249417371993687407793689664320085737172658479061763372419940684207083187367814913043619655717005) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (123427571285 : Int) * (12501041596457580803449665521317837710004295075960772837226649762634502966416042393014060480209078834063943644087654368338672119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1542973202783518258096431165041864101093616288144322779230484015279298444287860033431324935928307409495612090378851628336563100007471505126953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanP6) = N3.frac (1542973202783518258096431165041864101093616288144322779230484015279298444287860033431324935928307409495612090378851628336563100007471505126953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542973202783518258096431165041864101093616288144322779230484015279298444287860033431324935928307409495612090378851628336563100007471505126953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1542973202783518258096431165041864101093616288144322779230484015279298444287860033431324935928307409495612090378851628336563100007471505126953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanP6) / (13 : Rat)) = N3.frac (1542973202783518258096431165041864101093616288144322779230484015279298444287860033431324935928307409495612090378851628336563100007471505126953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((219952703648952629855619246764198527909249417371993687407793689664320085737172658479061763372419940684207083187367814913043619655717005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1542973202783518258096431165041864101093616288144322779230484015279298444287860033431324935928307409495612090378851628336563100007471505126953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanH0) - ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanP6) / (13 : Rat))) = N3.frac (3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((219952703648952629855619246764198527909249417371993687407793689664320085737172658479061763372419940684207083187367814913043619655717005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1542973202783518258096431165041864101093616288144322779230484015279298444287860033431324935928307409495612090378851628336563100007471505126953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3456784532959497318790759720527061294899405021644115214901778684099885517801923933560883632823543706106112356694235257873677526338045522059343390846746240913065 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanH0) + ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanP6) / (13 : Rat))) = N3.frac (3456784532959497318790759720527061294899405021644115214901778684099885517801923933560883632823543706106112356694235257873677526338045522059343390846746240913065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61713785643 : Int) * 1099511627776 - (123427571285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G004082P03AtanUp - q11EdgeS004G004082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3456784532959497318790759720527061294899405021644115214901778684099885517801923933560883632823543706106112356694235257873677526338045522059343390846746240913065 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanH0) + ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P03AtanUp - q11EdgeS004G004082P03AtanDown)) = N3.frac (3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082P03AtanSeries.lo = N3.frac (3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40b8fc13fd0948e2
  have hBridge52 : q11EdgeS004G004082P03AtanSeries.hi = N3.frac (3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74cb92d698e10ad1
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanH0) - ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanP6) / (13 : Rat))) = q11EdgeS004G004082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanH0) + ((q11EdgeS004G004082P03AtanDown * q11EdgeS004G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G004082P03AtanUp - q11EdgeS004G004082P03AtanDown)) = q11EdgeS004G004082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f5045cbaca5c4373 : q11EdgeS004G004082P03AtanShifted.lo = N3.frac (5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbf3b55e06047d48 : q11EdgeS004G004082P03AtanShifted.hi = N3.frac (5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanShifted_exact : atanS q11EdgeS004G004082P03AtanReduced = q11EdgeS004G004082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082P03AtanReduced q11EdgeS004G004082P03AtanRatio q11EdgeS004G004082P03AtanIndex q11EdgeS004G004082P03AtanSeries q11EdgeS004G004082P03AtanShifted
    q11EdgeS004G004082P03AtanIndex_exact q11EdgeS004G004082P03AtanRatio_exact q11EdgeS004G004082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G004082P03AtanSeries.lo = N3.frac (3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40b8fc13fd0948e2
  have hBridge9 : q11EdgeS004G004082P03AtanSeries.hi = N3.frac (3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74cb92d698e10ad1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3456784532957358757931701764221339641304656997999999462726410652727872066956746825917100658817207889744915722624674339516412437981171045602733035340640283881815 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G004082P03AtanSeries.lo) = N3.frac (5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3456784532987621151480556494539578104342611656892604335569047409197975662851188907555910901295207543788611355862414138696150278603710612872238099009070609108649 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G004082P03AtanSeries.hi) = N3.frac (5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G004082P03AtanShifted.lo = N3.frac (5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5045cbaca5c4373
  have hBridge21 : q11EdgeS004G004082P03AtanShifted.hi = N3.frac (5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbf3b55e06047d48
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G004082P03AtanSeries.lo) = q11EdgeS004G004082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G004082P03AtanSeries.hi) = q11EdgeS004G004082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G004082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5565b2799546042a : q11EdgeS004G004082P03AtanPositive.lo = N3.frac (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e07cfb7dca256bf0 : q11EdgeS004G004082P03AtanPositive.hi = N3.frac (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082P03AtanPositive_exact : atanP q11EdgeS004G004082P03AtanMagnitude = q11EdgeS004G004082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082P03AtanMagnitude q11EdgeS004G004082P03AtanReduced q11EdgeS004G004082P03AtanShifted q11EdgeS004G004082P03AtanPositive
    q11EdgeS004G004082P03AtanReduced_exact q11EdgeS004G004082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P03AtanMagnitude = N3.frac (44807438802446367677) (16700481228125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16700481228125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16700481228124999999 rfl
  have hInt7 : (1 : Int) * 16700481228125000000 < (44807438802446367677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28106957574321367676 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082P03AtanShifted.lo = N3.frac (5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5045cbaca5c4373
  have hBridge24 : q11EdgeS004G004082P03AtanShifted.hi = N3.frac (5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbf3b55e06047d48
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5260530759642833852523001923007391428356409259624779900575679218458501820954699464112931144566735232685913624505419228634735787892123820490990061577825381204935277825213785533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P03AtanShifted.hi) = N3.frac (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5260530759628403618753251474571438704872261900162266384942564833287996948476368469057440268837541956558447530945935298397190629938925664935474059085721913039088701410688440899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P03AtanShifted.lo) = N3.frac (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082P03AtanPositive.lo = N3.frac (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5565b2799546042a
  have hBridge46 : q11EdgeS004G004082P03AtanPositive.hi = N3.frac (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e07cfb7dca256bf0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082P03AtanShifted.hi) = q11EdgeS004G004082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082P03AtanShifted.lo) = q11EdgeS004G004082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082P03AtanValue_exact : atanI q11EdgeS004G004082P03AtanArgument = q11EdgeS004G004082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082P03AtanArgument q11EdgeS004G004082P03AtanMagnitude q11EdgeS004G004082P03AtanPositive q11EdgeS004G004082P03AtanValue
    q11EdgeS004G004082P03AtanMagnitude_exact q11EdgeS004G004082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P03AtanArgument = N3.frac (44807438802446367677) (16700481228125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16700481228125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16700481228124999999 rfl
  have hInt7 : (0 : Int) * 16700481228125000000 ≤ (44807438802446367677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44807438802446367677 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082P03AtanPositive.lo = N3.frac (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5565b2799546042a
  have hBridge10 : q11EdgeS004G004082P03AtanPositive.hi = N3.frac (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e07cfb7dca256bf0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1334838941582 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168718318631092419481525694351066699385864700676438969146809897195862314852314843229411250569193991131308828354303827630142495675807870079156681083326889672957197164899991552 rfl
  have hInt13 : (17900842218817663077449966704858007028573023554307146657312103108214115333230002188495674803133152118800763201492433865775493427567608274916113710400789562938549641906932226627 : Int) * 1099511627776 < ((1334838941582 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14576269674637078633992887295008853681773999395724546375080676070393172371052541689242278880312841284754860240298290512230876636435132882929561671443017302327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G004082P03AtanPositive.lo) = N3.frac (1334838941582) 1099511627776 := root129_rdn_cert (1334838941582 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1334838941584 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1289940227790870465206757409906714483792453763555677149706505467205257197444128059017619565320119989301131241826287426991839291821091090567491489598504486813317128443444330495 rfl
  have hInt17 : (17900842218832093311293442093260300607324542978716459774851016813866625132429470613389110852291869677590587745706327972392469430864069402170934808553447734869439810084089292221 : Int) * 1099511627776 ≤ (1334838941584 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13455047765477300588267655579453205897367410332845308194520980500383777488460728473454070565561915286585037826826306912869179840289849662441226862927839705186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G004082P03AtanPositive.hi) = N3.frac (1334838941584) 1099511627776 := root129_rup_cert (1334838941584 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082P03AtanValue.lo = N3.frac (667419470791) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G004082P03AtanValue.hi = N3.frac (83427433849) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1334838941582 : Int) * 549755813888 = (667419470791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082P03AtanPositive.lo) = q11EdgeS004G004082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1334838941584 : Int) * 68719476736 = (83427433849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082P03AtanPositive.hi) = q11EdgeS004G004082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082P03 : EV := ⟨⟨((-6708400219 : Rat) / 274877906944), ((-26833600715 : Rat) / 1099511627776)⟩, ⟨((585176350195 : Rat) / 1099511627776), ((1170352700589 : Rat) / 2199023255552)⟩, ⟨((667419470791 : Rat) / 549755813888), ((83427433849 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G004082P03AtU_exact : edge q11EdgeS004G004082P03U q11EdgeS004G004082Y = q11EdgeS004G004082P03 := by
  refine q11Edge082_exact q11EdgeS004G004082P03U q11EdgeS004G004082Y q11EdgeS004G004082P03LogArgument q11EdgeS004G004082P03AtanArgument q11EdgeS004G004082P03LogValue q11EdgeS004G004082P03AtanValue q11EdgeS004G004082P03
    q11EdgeS004G004082P03LogArgument_exact q11EdgeS004G004082P03AtanArgument_exact q11EdgeS004G004082P03LogValue_exact q11EdgeS004G004082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082P03U = N3.frac (134422316407339103031) (84251881569480001250) := rfl
  have hBridge5 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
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
  have hInt17 : 0 < (84251881569480001250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84251881569480001249 rfl
  have hInt18 : (0 : Int) * 84251881569480001250 ≤ (134422316407339103031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134422316407339103031 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082P03LogValue.lo = N3.frac (585176350195) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G004082P03LogValue.hi = N3.frac (1170352700589) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (585176350195 : Int) * (1099511627776 : Int) = (585176350195 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.lo) = N3.frac (585176350195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1170352700589 : Int) * (2199023255552 : Int) = (1170352700589 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.hi) = N3.frac (1170352700589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082P03AtanValue.lo = N3.frac (667419470791) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G004082P03AtanValue.hi = N3.frac (83427433849) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((585176350195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-514335277581 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.lo) - (1 : Rat)) = N3.frac (-514335277581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (84251881569480001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (134422316407339103031 : Int) * (-514335277581 : Int) * (92635923447649729816266014720000 : Int) = (-69138139422449768223044943448011 : Int) * 84251881569480001250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.lo) - (1 : Rat))) = N3.frac (-69138139422449768223044943448011) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (667419470791 : Int) * (1157949043095621622703325184 : Int) = (835966975742266293389765625 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082P03AtanValue.lo) = N3.frac (835966975742266293389765625) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (92635923447649729816266014720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-69138139422449768223044943448011 : Int) * 1157949043095621622703325184 + (835966975742266293389765625 : Int) * 92635923447649729816266014720000) * (92635923447649729816266014720000 : Int) = (-2260781363068464751863693448011 : Int) * 92635923447649729816266014720000 * 1157949043095621622703325184 := rfl
  have hBridge57 : ((q11EdgeS004G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P03AtanValue.lo)) = N3.frac (-2260781363068464751863693448011) (92635923447649729816266014720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1170352700589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1028670554963 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1028670554963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (84251881569480001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (134422316407339103031 : Int) * (-1028670554963 : Int) * (185271846895299459632532029440000 : Int) = (-138276278818149495481029405392853 : Int) * 84251881569480001250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.hi) - (1 : Rat))) = N3.frac (-138276278818149495481029405392853) (185271846895299459632532029440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (144743630386952702837915648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (83427433849 : Int) * (144743630386952702837915648 : Int) = (104495871967939853685234375 : Int) * 67401505255584001 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082P03AtanValue.hi) = N3.frac (104495871967939853685234375) (144743630386952702837915648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (144743630386952702837915648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (185271846895299459632532029440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-138276278818149495481029405392853 : Int) * 144743630386952702837915648 + (104495871967939853685234375 : Int) * 185271846895299459632532029440000) * (185271846895299459632532029440000 : Int) = (-4521562699186482763929405392853 : Int) * 185271846895299459632532029440000 * 144743630386952702837915648 := rfl
  have hBridge77 : ((q11EdgeS004G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P03AtanValue.hi)) = N3.frac (-4521562699186482763929405392853) (185271846895299459632532029440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92635923447649729816266014720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-26833600876 : Int) * 92635923447649729816266014720000 ≤ (-2260781363068464751863693448011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20871000683989538941580255166464 rfl
  have hInt80 : (-2260781363068464751863693448011 : Int) * 1099511627776 < ((-26833600876 : Int)+1) * 92635923447649729816266014720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71764922763660190874685759553535 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P03AtanValue.lo))) = N3.frac (-26833600876) 1099511627776 := root129_rdn_cert (-26833600876 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185271846895299459632532029440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-26833600715 : Int)-1) * 185271846895299459632532029440000 < (-4521562699186482763929405392853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30576062285736500626522292355071 rfl
  have hInt84 : (-4521562699186482763929405392853 : Int) * 1099511627776 ≤ (-26833600715 : Int) * 185271846895299459632532029440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154695784609562959006009737084928 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P03AtanValue.hi))) = N3.frac (-26833600715) 1099511627776 := root129_rup_cert (-26833600715 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082P03.g.lo = N3.frac (-6708400219) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-26833600876 : Int) * 274877906944 = (-6708400219 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P03AtanValue.lo))) = q11EdgeS004G004082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082P03.g.hi = N3.frac (-26833600715) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-26833600715 : Int) * 1099511627776 = (-26833600715 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082P03AtanValue.hi))) = q11EdgeS004G004082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082P03.l.lo = N3.frac (585176350195) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (585176350195 : Int) * 1099511627776 = (585176350195 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.lo) = q11EdgeS004G004082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082P03.l.hi = N3.frac (1170352700589) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1170352700589 : Int) * 2199023255552 = (1170352700589 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082P03LogValue.hi) = q11EdgeS004G004082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082P03.a.lo = N3.frac (667419470791) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (667419470791 : Int) * 549755813888 = (667419470791 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G004082P03AtanValue.lo = q11EdgeS004G004082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082P03.a.hi = N3.frac (83427433849) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (83427433849 : Int) * 68719476736 = (83427433849 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G004082P03AtanValue.hi = q11EdgeS004G004082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082P03_exact : edge (q11EdgeS004G004082X - pinnedEdge 3) q11EdgeS004G004082Y = q11EdgeS004G004082P03 := by
  rw [q11EdgeS004G004082P03U_exact]
  exact q11EdgeS004G004082P03AtU_exact

end Li2Lean.P0.Q11Data
end
